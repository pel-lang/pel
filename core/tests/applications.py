from contextlib import contextmanager
from hashlib import sha256
import json
import os
import select
import signal
import shutil
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import application
import objects

ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"
EXAMPLE = ROOT / "examples/reverse_lines"


def identity(path):
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": sha256(data).hexdigest()}


class Applications(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.work = Path(directory.name)

    def invoke(self, *args, data=b"", status=0, env=None):
        result = subprocess.run(args, input=data, capture_output=True, cwd=self.work, timeout=60, env=env)
        self.assertEqual(result.returncode, status, (args, result.stderr[-700:]))
        return result

    @contextmanager
    def watching(self, *command, timeout=10):
        with subprocess.Popen([*command, "--watch"], cwd=self.work, start_new_session=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as child:
            def edit(source=None, text=None):
                if source:
                    if text is None:
                        source.unlink()
                    else:
                        staged = source.with_suffix(".saving")
                        staged.write_bytes(text.encode() if isinstance(text, str) else text)
                        staged.replace(source)
                report = b""
                while b"waiting for a change" not in report:
                    self.assertTrue(select.select([child.stdout], [], [], timeout)[0], (source, report))
                    data = os.read(child.stdout.fileno(), 65536)
                    self.assertTrue(data, report)
                    report += data
                return report.split(b" changed\n")[-1].split(b"waiting for a change")[0]

            try:
                yield edit
            finally:
                if child.poll() is None:
                    child.send_signal(signal.SIGINT)
                try:
                    child.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    child.kill()
                    raise
            self.assertEqual(child.returncode, 0, child.stdout.read(1500) if child.returncode else None)

    def test_generic_numbers_are_checked_before_the_call(self):
        main = self.work / "main.pel"
        main.write_text("""use vector: Vector, vector, append, items;
use ring: Ring, ring, push_back, front;

fn add(bytes: &mut Vector[u8], n: usize) -> error with alloc {
    return append(bytes, n + 1);
}

fn enqueue(n: i64, readings: &mut Ring[i32]) -> error with alloc {
    return push_back(readings, n);
}

fn main() -> error with alloc {
    let mut bytes = vector[u8]()?;
    add(bytes, 254)?;
    match try add(bytes, 255) {
        ok { return 1; }
        error(code) { if code != 34 { return 2; } }
    }
    if items(bytes).len() != 1 || items(bytes)[0] != 255 { return 3; }
    let mut readings = ring[i32](2)?;
    match try enqueue(-2147483649, readings) {
        ok { return 4; }
        error(code) { if code != 34 { return 5; } }
    }
    if front(readings).len() != 0 { return 6; }
    enqueue(-2147483648, readings)?;
    if front(readings)[0] != -2147483648 { return 7; }
    return 0;
}
""")
        for flags in ([], ["--without-search"]):
            self.invoke(PEL, "run", self.work, *flags)

    def test_concrete_generic_functions(self):
        main = self.work / "main.pel"
        main.write_text("""use picks: shorter, clamp as count;
use other: clamp as limit;

fn clamp_8(x: usize) -> usize { return x; }

fn main() -> error {
    let mut a = local_array[u8](6);
    let mut b = local_array[u16](7);
    let mut c = local_array[usize](8);
    if count(a, 9) != 6 || count(b, 9) != 7 { return 3; }
    if shorter(b, a) != 6 || shorter(a, c) != 6 { return 4; }
    if limit(a, 3) != 2 || clamp_8(count(c, 9)) != 8 { return 2; }
    return 0;
}
""")
        (self.work / "picks.pel").write_text("""fn shorter[A, B](a: &[A], b: &[B]) -> usize {
    if a.len() < b.len() { return a.len(); }
    return b.len();
}

fn clamp[T](xs: &[T], n: usize) -> usize {
    if n < xs.len() { return n; }
    return xs.len();
}
""")
        (self.work / "other.pel").write_text("""fn clamp[T](xs: &[T], n: usize) -> usize {
    if n == 0 { return 0; }
    return n - 1;
}
""")
        names = ["picks.clamp[u8]", "picks.clamp[u16]", "picks.clamp[u64]", "picks.shorter[u16,u8]",
                 "picks.shorter[u8, usize]", "other.clamp[u8]", "main.clamp_8"]
        expected = [name.replace("u64", "usize").replace(" ", "") for name in names]
        keep = [word for name in names for word in ("--keep-call", name)]
        app, obj, proof = [self.work / name for name in ("app", "objects", "proof")]
        self.invoke(PEL, "build", main, *keep, "--objects", obj, "-o", app)
        self.invoke(app)
        result = self.invoke(PEL, "check", main, *names, *keep, "--exact-result", "--json", "--out", proof)
        report = json.loads(result.stdout)
        self.assertEqual(report["program_status"], "open")
        rows = report["components"]
        self.assertEqual([row["function"] for row in rows], expected)
        self.assertEqual(len({row["symbol"] for row in rows}), len(names))
        policies = []
        for i, row in enumerate(rows):
            self.assertTrue(row["component"]["accepted"])
            self.assertEqual(row["component"]["receipt"]["Symbol"], row["symbol"])
            self.assertGreater(row["direct_branches"], 0)
            policy = self.work / f"entry{i}.peli"
            policy.write_text(row["declaration"])
            policies.append(policy)
        verify = [PEL, "verify", proof, *policies, "--object", obj / "pel.program.o", "--program", app, "--json"]
        self.assertTrue(json.loads(self.invoke(*verify).stdout)["accepted"])
        for bad in ("picks.clamp", "picks.clamp[u32]", "main.count[u8]", "picks.shorter[u8,u16]",
                    "picks.shorter[u8]", "other.clamp[u16]", "picks.clamp[bool]"):
            stale = self.work / "stale"
            rejected = self.invoke(PEL, "build", main, "--keep-call", bad, "-o", stale, status=1)
            self.assertIn(b"no eligible local function", rejected.stderr)
            if bad == "picks.clamp":
                self.assertIn(b"picks.clamp[u8]", rejected.stderr)
                self.assertIn(b"picks.clamp[u16]", rejected.stderr)
            if bad.startswith("picks.clamp"):
                self.assertNotIn(b"other.clamp", rejected.stderr)
            if bad.startswith("other.clamp"):
                self.assertNotIn(b"picks.clamp", rejected.stderr)
            self.assertFalse(stale.exists())
        self.invoke(PEL, "check", main, "picks.clamp[u64]", "picks.clamp[usize]", status=2)

    def test_generic_diagnostics_use_the_callers_vocabulary(self):
        main = self.work / "main.pel"
        source = """use slice: position as locate;

fn main() -> error {
    let n: usize = 98;
    if locate("abc", n) != 1 { return 1; }
    return 0;
}
"""
        main.write_text(source.replace(", n)", ", n == 98)"))
        result = self.invoke(PEL, "check", "--types", main, status=1)
        self.assertIn(b"main.pel:5:", result.stderr)
        self.assertIn(b"type argument 1 of 'locate'", result.stderr)
        self.assertIn(b"u8 and bool", result.stderr)
        self.assertNotIn(b"local5_slice", result.stderr)
        main.write_text(source)
        self.invoke(PEL, "run", main)
        main.write_text(source.replace("locate(", "locate[u8]("))
        self.invoke(PEL, "run", main)
        for cmd in (("define", main, "locate[u8]"), ("build", main, "--keep-call", "locate[u8]")):
            bad = self.invoke(PEL, *cmd, status=2)
            self.assertIn(b"defining module", bad.stderr)
        bad = self.invoke(PEL, "build", main, "--keep-call", "main.locate[u8]", status=1)
        self.assertIn(b"renamed import", bad.stderr)

    def test_generic_search_uses_the_selected_width_in_the_loop_and_contract(self):
        main = self.work / "main.pel"
        main.write_text("""use slice: position as locate;

fn main() -> error {
    let mut words = local_array[usize](4);
    let mut shorts = local_array[u16](3);
    shorts[1] = 65535;
    words[2] = 65536;
    if locate("aba", 97) != 0 || locate("aba", 99) != 3 { return 1; }
    if locate(shorts, 65535) != 1 || locate(shorts, 1) != 3 { return 2; }
    if locate(words, 65536) != 2 || locate(words, 0) != 0 { return 3; }
    if locate("", 255) != 0 { return 4; }
    return 0;
}
""")
        names = [f"slice.position[{ty}]" for ty in ("u8", "u16", "usize")]
        keep = [arg for name in names for arg in ("--keep-call", name)]
        app, obj, proof = [self.work / name for name in ("app", "objects", "proof")]
        self.invoke(PEL, "build", main, *keep, "--objects", obj, "-o", app)
        self.invoke(app)
        result = self.invoke(PEL, "check", main, *names, *keep, "--exact-result", "--json", "--out", proof)
        report = json.loads(result.stdout)
        self.assertEqual(report["program_status"], "open")
        self.assertEqual([row["function"] for row in report["components"]], names)
        pages = []
        for row, ty, limit in zip(report["components"], ("u8", "u16", "u64"), (255, 65535, None)):
            self.assertTrue(row["component"]["accepted"])
            self.assertGreater(row["direct_branches"], 0)
            bound = "" if limit is None else f"    requires needle <= {limit}\n"
            page = self.work / f"{ty}.peli"
            page.write_text(f"""fn {row['symbol']}(data: &[{ty}], needle: usize) -> usize
    stack 0
{bound}    ensures result <= data.len(),
        result < data.len() ==> data[result] == needle,
        forall j in 0..result: data[j] != needle;
""")
            pages.append(page)
        verify = [PEL, "verify", proof, *pages, "--object", obj / "pel.program.o", "--program", app, "--json"]
        self.assertTrue(json.loads(self.invoke(*verify).stdout)["accepted"])
        pages[0].write_text(pages[0].read_text().replace("<= 255", "<= 256"))
        bad = json.loads(self.invoke(*verify, status=1).stdout)
        self.assertFalse(bad["accepted"])
        self.assertEqual([row["component"]["accepted"] for row in bad["components"]], [False, True, True])

    def test_private_callbacks_cross_modules_without_exporting_names(self):
        for module, step in (("left", 1), ("right", 3)):
            (self.work / f"{module}.pel").write_text("""seal {
    private fn adjust(n: usize) -> usize { return n + STEP; }
    private fn double(n: usize) -> usize { return n * 2; }
    fn choose() -> fn(usize) -> usize { return fn adjust; }
    fn direct(n: usize) -> usize { return double(n); }
}
""".replace("STEP", str(step)))
        main = self.work / "main.pel"
        main.write_text("""use left: choose as first, direct;
use right: choose as second;

fn run(n: usize, other: bool) -> usize {
    let mut op = first();
    if other { op = second(); }
    return op(n);
}

fn main() -> error {
    if run(8, false) != 9 || run(8, true) != 11 || direct(8) != 16 { return 1; }
    return 0;
}
""")
        for index, mode in enumerate(([], ["--without-search"])):
            app, report = self.work / f"app{index}", self.work / f"open{index}.json"
            self.invoke(PEL, "build", self.work, *mode, "-o", app, "--obligations", report)
            self.invoke(app)
            model = json.loads(report.read_bytes())
            self.assertEqual(model["status"], "open")
            self.assertEqual(model["components"], {})
            functions = model["functions"]
            targets = {"pel_local.local4_left_adjust", "pel_local.local5_right_adjust"}
            lifts = {name.replace("lift..", "") for name in functions if name.startswith("pel_local.lift..")}
            self.assertEqual(lifts, targets)
            dispatch, = [name for name in functions if name.startswith("pel_local.invoke..")]
            self.assertCountEqual(functions[dispatch]["calls"], targets)
            for name, function in functions.items():
                if name != dispatch:
                    self.assertTrue(targets.isdisjoint(function["calls"]), name)
        left = self.work / "left.pel"
        sealed, original = left.read_text(), main.read_text()
        by_name = original.replace("choose as first", "adjust as first").replace("first()", "fn first")
        self.assert_edits(self.work, [
            (None, None, 0),
            (main, by_name, 1),
            (left, sealed.replace("private fn adjust", "fn adjust"), 0),
            (left, sealed, 1),
            (main, original, 0),
        ])
        for imports, call, reason in [
            ("use left: adjust as hidden;", "let op = fn hidden; return op(1);", b"private to its seal"),
            ("use left: adjust;", "return adjust(1);", b"private to its seal"),
            ("use left;", "let op = fn adjust; return op(1);", b"unknown call"),
        ]:
            main.write_text(f"{imports}\nfn main() -> error {{ {call} }}")
            result = self.invoke(PEL, "check", "--types", self.work, status=1)
            self.assertIn(reason, result.stderr)

    def test_local_entries_use_the_defining_module_and_stay_local(self):
        main = self.work / "main.pel"
        main.write_text("""use window: length;
use other: amount;

fn finish(n: usize, m: usize) -> usize {
    if n < m { return m - n; }
    return 0;
}

fn main() -> error {
    if length(1, 3, 8) != 4 || length(5, 6, 8) != 8 { return 2; }
    if amount(6) != 5 || finish(2, 8) != 6 { return 3; }
    return 0;
}
""")
        (self.work / "window.pel").write_text("""seal {
    private fn bound(start: usize, width: usize, limit: usize) -> usize
        requires start <= limit
    {
        if width >= limit - start { return limit; }
        return start + width;
    }

    fn length(start: usize, width: usize, limit: usize) -> usize {
        return bound(start, width, limit);
    }
}
""")
        other = self.work / "other.pel"
        other.write_text("""fn bound(value: usize) -> usize {
    if value == 0 { return 0; }
    return value - 1;
}

fn amount(value: usize) -> usize {
    return bound(value);
}
""")
        names = ["window.bound", "other.bound", "main.finish"]
        keep = [value for name in names for value in ("--keep-call", name)]
        ask = (PEL, "goals", self.work, names[0], "--exact-result", "--json")
        missing = json.loads(self.invoke(*ask, status=1).stdout)
        self.assertTrue(missing["inlined"])
        self.assertIn("--keep-call window.bound", missing["object_issue"])
        self.assertIn("--expressions", missing["object_issue"])
        self.assertFalse(missing["verified"])
        app, parts, proof = [self.work / name for name in ("app", "objects", "proof")]
        for command in (["check", self.work, "--exact-result"], ["check", self.work, "--keep-call", names[0]]):
            refused = self.invoke(PEL, *command, status=2)
            self.assertIn(b"module.name", refused.stderr)
        refused = self.invoke(PEL, "build", self.work, "--keep-call", "bound", "-o", app, status=1)
        self.assertIn(b"other.bound or window.bound", refused.stderr)
        denied = json.loads(self.invoke(PEL, "check", main, "bound", "--exact-result", "--json", status=1).stdout)
        self.assertIn("other.bound or window.bound", denied["component"]["reason"])
        flags = [*keep, "--exact-result", "--json"]
        self.invoke(PEL, "build", self.work, *keep, "-o", app, "--objects", parts)
        self.invoke(app)
        obj = parts / "pel.program.o"
        checked = json.loads(self.invoke(PEL, "check", main, *names, *flags, "--out", proof).stdout)
        self.assertEqual(checked["program_status"], "open")
        reports = checked["components"]
        self.assertEqual([part["function"] for part in reports], names)
        self.assertEqual(len({part["symbol"] for part in reports}), len(names))
        declarations = []
        for name, part in zip(names, reports, strict=True):
            self.assertGreater(part["direct_branches"], 0)
            self.assertFalse(part.get("inlined"))
            self.assertTrue(part["component"]["accepted"])
            symbol = part["symbol"]
            page = self.work / (name + ".peli")
            page.write_text(part["declaration"])
            self.assertEqual(part["component"]["receipt"]["Symbol"], symbol)
            self.assertEqual(part["component"]["receipt"]["Linked"], identity(app)["sha256"])
            declarations.append(page)
        self.assertEqual((proof / "component.o").read_bytes(), obj.read_bytes())
        verify = [PEL, "verify", proof, *declarations, "--object", obj, "--program", app, "--json"]
        self.assertTrue(json.loads(self.invoke(*verify).stdout)["accepted"])
        before = declarations[0].read_text()
        declarations[0].write_text(before.replace("result == limit", "result == start"))
        parts = json.loads(self.invoke(*verify, status=1).stdout)["components"]
        self.assertEqual([row["component"]["accepted"] for row in parts], [False, True, True])
        self.assertNotIn("receipt", parts[0]["component"])
        hint = self.invoke(PEL, "define", "window.pel", "bound", "--exact-result", *keep, status=2)
        self.assertIn(b"pel define . window.bound --exact-result --keep-call window.bound", hint.stderr)
        for name in ("bound", "missing.bound", "window.finish", "main.main", "pel_local.finish"):
            refused = self.invoke(PEL, "define", main, name, "--exact-result", status=2)
            self.assertNotIn(b"Traceback", refused.stderr)
        other.write_text(other.read_text().replace("bound", "next"))
        self.invoke(PEL, "build", self.work, *keep, "-o", self.work / "stale", status=1)
        self.assertFalse((self.work / "stale").exists())
        main.write_text("use window: bound;\nfn main() -> error { return bound(1, 3, 8); }")
        denied = self.invoke(PEL, "check", "--types", main, status=1)
        self.assertIn(b"private", denied.stderr)

    def test_inlined_scan_suggests_a_separate_entry_or_a_loop_declaration(self):
        project = self.work / "input fields"
        project.mkdir()
        (project / "main.pel").write_text("""use scan: stop;
use io: read_all, write_all;

fn main() -> error with io {
    let data = read_all(0)?;
    let end = stop(data, 1);
    return write_all(1, data[..end]);
}
""")
        (project / "scan.pel").write_text("""fn stop(data: &[u8], start: usize) -> usize {
    for i in start..data.len() {
        if data[i] == 44 { return i; }
    }
    return data.len();
}
""")
        name = "scan.stop"
        program = self.work / "original"
        self.invoke(PEL, "build", project, "-o", program)
        failed = self.invoke(PEL, "check", project, name, "--exact-result", "--json", status=1)
        missing = json.loads(failed.stdout)
        self.assertTrue(missing["inlined"])
        self.assertNotIn("--expressions", missing["component"]["reason"])
        no_match = self.invoke(PEL, "check", project, name, "--without-search", "--expressions", "--json", status=1)
        retry = json.loads(no_match.stdout)["component"]["reason"]
        self.assertIn("--without-search --keep-call scan.stop", retry)
        out = self.work / "ranges"
        sites = self.invoke(PEL, "sites", project, name, "--program", program, "--out", out, status=1)
        self.assertFalse(out.exists())
        self.assertIn(b"ordered input", sites.stderr)
        for reason in [missing["component"]["reason"], retry, sites.stderr.decode()]:
            self.assertIn("--keep-call scan.stop", reason)
            self.assertIn("--exact-result", reason)
            self.assertIn("pel sites FILE.peli --loops", reason)
        goals = json.loads(self.invoke(PEL, "goals", project, name, "--exact-result", "--json", status=1).stdout)
        self.assertEqual(goals["check"], ["pel", "check", str(project), name, "--exact-result", "--keep-call", name])
        kept = json.loads(self.invoke(PEL, *goals["check"][1:], "--json").stdout)
        self.assertEqual(kept["declaration"], missing["declaration"])
        self.assertTrue(kept["component"]["accepted"])
        self.assertNotEqual(kept["component"]["receipt"]["Linked"], identity(program)["sha256"])

    def test_exact_record_return_binds_output_storage_and_padding(self):
        path = self.work / "main.pel"
        path.write_text("""struct Position { x: usize, y: usize }
struct Record { marker: u8, count: u16, pos: Position }

fn read_record(data: &[u8]) -> Record
    requires data.len() == 7
{
    let p = Position { x: data[3: le u16], y: data[5: le u16] };
    return Record { marker: data[0], count: data[1: le u16], pos: p };
}

fn main() -> error {
    let row = read_record("Example");
    if row.marker != 69 || row.count != 24952 { return 1; }
    if row.pos.x != 28781 || row.pos.y != 25964 { return 2; }
    return 0;
}
""")
        name = "main.read_record"
        options = ("--keep-call", name)
        target = self.work / "run"
        objects = self.work / "objects"
        self.invoke(PEL, "build", path, *options, "-o", target, "--objects", objects)
        self.invoke(target)
        expected = self.work / "record.peli"
        law = """fn pel_local_read_record(input: &[u8], out: &mut [u8; 24]) -> usize
    stack 0
    requires input.len() == 7
    ensures result == 0,
        out[0] == input[0], out[2: le u16] == input[1: le u16],
        out[8: le u64] == input[3: le u16], out[16: le u64] == input[5: le u16],
        out[1] == old(out[1]), out[4] == old(out[4]), out[5] == old(out[5]),
        out[6] == old(out[6]), out[7] == old(out[7]);
"""
        expected.write_text(law)
        inferred = self.invoke(PEL, "define", path, name, "--exact-result").stdout
        proof = self.work / "proof"
        self.invoke(PEL, "check", path, name, "--exact-result", *options, "--out", proof)
        self.assertEqual(inferred, (proof / "contract.peli").read_bytes())
        self.assertEqual(identity(target), identity(proof / "program"))
        verify = (PEL, "verify", proof, expected, "--program", target, "--object",
                  objects / "pel.program.o", "--json")
        self.assertTrue(json.loads(self.invoke(*verify).stdout)["accepted"])
        for other in [law.replace("old(out[1])", "0"), law.replace("input[3:", "input[4:")]:
            expected.write_text(other)
            self.assertFalse(json.loads(self.invoke(*verify, status=1).stdout)["accepted"])

    def test_read_advances_the_supplied_scalar_only_on_success(self):
        source = self.work / "main.pel"
        source.write_text(r"""fn next_word(input: &[u8], pos: &mut usize) -> (usize, error) {
    let before = pos;
    if before > input.len() || input.len() - before < 2 { fail 22; }
    let value = input[before: le u16];
    pos = before + 2;
    return (value, 0);
}

fn main() -> error {
    let text = "a\x0f\x02\x20\x03.";
    let mut p = 1;
    if next_word(text, p)? != 527 || p != 3 {return 1;}
    if next_word(text, p)? != 800 || p != 5 {return 2;}
    match try next_word(text, p) {
        ok(v) {return 3;}
        error(e) { if e != 22 || p != 5 {return 4;} }
    }
    p = 18446744073709551615;
    match try next_word(text, p) {
        ok(v) {return 5;}
        error(e) { if e != 22 || p != 18446744073709551615 {return 6;} }
    }
    return 0;
}
""")
        name = "main.next_word"
        keep = ("--keep-call", name)
        app, directory, proof = [self.work / label for label in ("app", "objects", "proof")]
        self.invoke(PEL, "build", source, *keep, "-o", app, "--objects", directory)
        self.invoke(app)
        plain = self.work / "ordinary"
        self.invoke(PEL, "build", source, *keep, "--without-search", "-o", plain)
        self.invoke(plain)
        expected = self.work / "cursor.peli"
        law = """fn pel_local_next_word(bytes: &[u8], cursor: &mut [u64; 1]) -> (usize, error)
    stack 0
    ensures old(cursor[0]) > bytes.len() ==> result.0 == 0 && result.1 == 22 && cursor[0] == old(cursor[0]),
        old(cursor[0]) <= bytes.len() && bytes.len() - old(cursor[0]) < 2 ==> result.0 == 0 && result.1 == 22 && cursor[0] == old(cursor[0]),
        old(cursor[0]) <= bytes.len() && bytes.len() - old(cursor[0]) >= 2 ==> result.0 == bytes[old(cursor[0]): le u16] && result.1 == 0 && cursor[0] == old(cursor[0]) + 2;
"""
        expected.write_text(law)
        self.invoke(PEL, "check", source, name, *keep, "--exact-result", "--out", proof)
        self.assertEqual(identity(app), identity(proof / "program"))
        verify = (PEL, "verify", proof, expected, "--object", directory / "pel.program.o", "--program", app, "--json")
        checked = json.loads(self.invoke(*verify).stdout)
        self.assertEqual(checked["scope"], "component")
        self.assertEqual(checked["program_status"], "open")
        self.assertEqual(checked["receipt"]["Linked"], identity(app)["sha256"])
        self.assertEqual(checked["receipt"]["Symbol"], "pel_local_next_word")
        for wrong in [law.replace("+ 2;", "+ 1;"), law.replace("== old(cursor[0]),", "== 0,", 1),
                      law.replace("le u16", "be u16")]:
            expected.write_text(wrong)
            self.assertFalse(json.loads(self.invoke(*verify, status=1).stdout)["accepted"])

    def test_exact_record_update_preserves_partial_progress(self):
        source = ROOT / "examples/records"
        name = "main.record"
        keep = ("--keep-call", name)
        app, directory, proof = [self.work / label for label in ("app", "objects", "proof")]
        self.invoke(PEL, "build", source, *keep, "-o", app, "--objects", directory)
        text = self.work / "records"
        text.write_bytes(b"abcdefgh\nxx\n123456789")
        self.assertEqual(self.invoke(app, text, "3").stdout, b"3 2 9 0\n")
        proposal = self.invoke(PEL, "define", source, name, *keep, "--exact-result").stdout.decode()
        self.assertIn("stats: &mut [u64; 4]", proposal)
        self.assertIn("old(stats[1]).add_high(1) != 0 ==> result == 75 && stats[0] == old(stats[0]) + 1", proposal)
        page = self.work / "stats.peli"
        page.write_text(proposal)
        self.invoke(PEL, "check", source, name, *keep, "--exact-result", "--out", proof)
        verify = (PEL, "verify", proof, page, "--object", directory / "pel.program.o", "--program", app, "--json")
        self.assertTrue(json.loads(self.invoke(*verify).stdout)["accepted"])
        page.write_text(proposal.replace("old(stats[0]) + 1", "old(stats[0])", 1))
        self.assertFalse(json.loads(self.invoke(*verify, status=1).stdout)["accepted"])

    def test_checked_read_into_an_inlined_decision(self):
        (self.work / "main.pel").write_text("""use io: read_all, write_all;
use process: argument_count;

fn delimiter(c: usize) -> bool {
    return c == 44 || c == 59 || c == 9;
}

fn field(bytes: &[u8], at: usize) -> error with io {
    if at >= bytes.len() { return 2; }
    if !delimiter(bytes[at]) { return 3; }
    return write_all(1, bytes[..at]);
}

fn main() -> error with io {
    let input = read_all(0)?;
    return field(input, argument_count());
}
""")
        program = self.work / "field"
        self.invoke(PEL, "build", self.work, "-o", program)
        for c in range(256):
            delimiter = c in (9, 44, 59)
            response = self.invoke(program, "next", data=bytes([65, c]), status=0 if delimiter else 1)
            self.assertEqual(response.stdout, b"A" if delimiter else b"")
        for args in ((), ("next",), ("a", "b")):
            self.assertFalse(self.invoke(program, *args, data=b","[:len(args)], status=1).stdout)

        proof = self.work / "decision"
        name = "main.delimiter"
        check = self.invoke(PEL, "check", self.work, name, "--expressions", "--from-entry",
                            "--program", program, "--out", proof, "--json")
        result = json.loads(check.stdout)
        self.assertTrue(result["component"]["accepted"])
        site = result["site"]
        read = {"read": "u8", "base": 0, "length": 1, "index": 2}
        entry = {"inputs": [read], "frame": 0, "check": 0, "outside": 8}
        self.assertEqual(site["entry"], entry)
        self.assertEqual(site["symbol"], "pel_local_field")
        self.assertEqual(site["inputs"], [1])
        self.assertEqual(site["program"], identity(program)["sha256"])
        declaration, location = self.work / "delimiter.peli", self.work / "at.json"
        declaration.write_bytes(self.invoke(PEL, "define", self.work, name, "--exact-result").stdout)
        self.assertEqual(result["declaration"], declaration.read_text())
        proposed = self.invoke(PEL, "sites", declaration, "--program", program,
                               "--expressions", "--from-entry", "--json")
        self.assertEqual(json.loads(proposed.stdout)["proposals"], [site])
        verify = (PEL, "verify", proof, declaration, "--site", location, "--from-entry", "--json", "--program")
        location.write_text(json.dumps(site))
        replay = json.loads(self.invoke(*verify, program, "--python").stdout)
        self.assertTrue(replay["accepted"])
        self.assertTrue(replay["python"])
        self.assertEqual(replay["receipt"], result["component"]["receipt"])
        self.assertEqual(replay["receipt"]["Predicate"], "entered")
        for report in (result, replay):
            self.assertEqual(report["scope"], "linked-site")
            self.assertEqual(report["entry_status"], "proved")
            self.assertEqual(report["function_status"], "open")
            self.assertEqual(report["caller_status"], "open")
            self.assertEqual(report["program_status"], "open")
        for change in ({"frame": 16}, {"frame": False}, {"check": False}, {"check": 8},
                       {"outside": 12}, {"outside": 24}, {"outside": site["offset"] - 4},
                       {"inputs": [read | {"index": 3}]}, {"inputs": [read | {"base": False}]},
                       {"inputs": [read | {"length": 2}]}, {"inputs": [read | {"read": "u16"}]}):
            with self.subTest(change=change):
                location.write_text(json.dumps(dict(site, entry=entry | change)))
                self.assertFalse(json.loads(self.invoke(*verify, program, status=1).stdout)["accepted"])

        body = bytearray(program.read_bytes())
        start = replay["program"]["at"]
        wrong, failed = self.work / "wrong", self.work / "failed"
        for at, bit in ((entry["check"] + 4, 1), (site["offset"] - 4, 32)):
            altered = body.copy()
            altered[start + at] ^= bit
            wrong.write_bytes(altered)
            location.write_text(json.dumps(dict(site, program=identity(wrong)["sha256"])))
            self.assertFalse(json.loads(self.invoke(*verify, wrong, status=1).stdout)["accepted"])
            changed = self.invoke(PEL, "check", declaration, "--program", wrong, "--site", location,
                                  "--from-entry", "--out", failed, "--json", status=1)
            self.assertFalse(json.loads(changed.stdout)["component"]["accepted"])
            self.assertFalse(failed.exists())

    def test_scaled_read_into_an_inlined_decision(self):
        source = """use io: read_all, write_all;
use process: argument_count;

fn marker(n: usize) -> bool {
    return n == 127 || n == 169 || n == 769;
}

fn lookup(words: &[u16], at: usize) -> error with io {
    if at >= words.len() { return 2; }
    if !marker(words[at]) { return 3; }
    return write_all(1, "yes");
}

fn main() -> error with io {
    let raw = read_all(0)?;
    let entries = le_view[u16](raw)?;
    return lookup(entries, argument_count());
}
"""
        declaration = self.work / "marker.peli"
        declaration.write_text("""spec fn accepts(v_n: usize) -> bool {
    v_n == 127 || v_n == 169 || v_n == 769
}

fn pel_local_marker(n: usize) -> bool
    stack 0
    ensures result == accepts(n);
""")
        for width in (2, 4, 8):
            kind = f"u{8 * width}"
            with self.subTest(kind=kind):
                main = self.work / "main.pel"
                main.write_text(source.replace("[u16]", f"[{kind}]"))
                program = self.work / kind
                self.invoke(PEL, "build", main, "-o", program)
                for words, expected in (([], False), ([127], False), ([7, 127], True), ([169, 769], True),
                                        ([169, 259], False), ([769, 0], False), ([127, 127 + (1 << 8)], False),
                                        ([1, (1 << (8 * width)) - 1], False)):
                    data = b"".join(n.to_bytes(width, "little") for n in words)
                    reply = self.invoke(program, "second", data=data, status=0 if expected else 1)
                    self.assertEqual(reply.stdout, b"yes" if expected else b"")
                proof = self.work / (kind + ".proof")
                claim = (PEL, "check", main, "main.marker", "--expressions", "--from-entry",
                         "--program", program, "--out", proof, "--json")
                result = json.loads(self.invoke(*claim).stdout)
                self.assertTrue(result["component"]["accepted"])
                site = result["site"]
                read = {"read": kind, "base": 0, "length": 1, "index": 2}
                self.assertEqual(site["entry"]["inputs"], [read])
                self.assertEqual(result["entry_status"], "proved")
                self.assertEqual(result["component"]["receipt"]["Predicate"], "entered")
                sites = self.invoke(PEL, "sites", declaration, "--program", program,
                                    "--expressions", "--from-entry", "--json")
                self.assertEqual(json.loads(sites.stdout)["proposals"], [site])
                location = self.work / "site.json"
                location.write_text(json.dumps(site))
                verify = (PEL, "verify", proof, declaration, "--site", location, "--from-entry",
                          "--program", program, "--json")
                replay = json.loads(self.invoke(*verify).stdout)
                self.assertTrue(replay["accepted"])
                self.assertEqual(replay["receipt"], result["component"]["receipt"])
                self.assertEqual(replay["entry_status"], "proved")
                for field in ("caller_status", "function_status", "program_status"):
                    self.assertEqual(replay[field], "open")
                wrong = site["entry"] | {"inputs": [read | {"read": "u8"}]}
                location.write_text(json.dumps(dict(site, entry=wrong)))
                rejected = json.loads(self.invoke(*verify, status=1).stdout)
                self.assertFalse(rejected["accepted"])
                self.assertEqual(rejected["entry_status"], "open")
                changed = self.invoke(PEL, "check", declaration, "--program", program, "--site", location,
                                      "--from-entry", "--json", status=1)
                self.assertFalse(json.loads(changed.stdout)["component"]["accepted"])

    def test_inlined_decision_in_the_default_program(self):
        (self.work / "main.pel").write_text("""use process: argument_count;
use io: write_all;

struct Segment { begin: usize, end: usize, capacity: usize }

fn valid(row: Segment) -> bool {
    return row.begin < row.end && row.end <= row.capacity;
}

fn emit(data: &[u8], row: Segment) -> error with io {
    if data.len() != 3 { return 6; }
    if !valid(row) { return 4; }
    if row.end > data.len() { return 5; }
    return write_all(1, data[row.begin..row.end]);
}

fn main() -> error with io {
    let stop = argument_count();
    return emit("ABC", Segment { begin: 0, end: stop, capacity: 3 });
}
""")
        program = self.work / "program"
        self.invoke(PEL, "build", self.work, "-o", program)
        for n in range(5):
            good = 0 < n <= 3
            result = self.invoke(program, *(["item"] * n), status=0 if good else 1)
            self.assertEqual(result.stdout, b"ABC"[:n] if good else b"")

        proof, declaration, location = [self.work / name for name in ("claim", "valid.peli", "site.json")]
        name = "main.valid"
        define = (PEL, "define", self.work, name)
        source = self.invoke(*define, "--exact-result").stdout
        self.assertIn(b"row: &[u64; 3]", source)
        fixed = ("--specialize", "row.begin=0", "--specialize", "row.capacity=3")
        check = (PEL, "check", self.work, name, "--expressions", "--program", program)
        scalar = self.work / "scalar"
        statement = self.invoke(*define, *fixed).stdout
        self.assertEqual(statement.split(b"\nfn ")[0], source.split(b"\nfn ")[0])
        self.assertIn(b"(row_end: usize)", statement)
        self.assertIn(b"accepts_record(0, row_end, 3)", statement)
        draft = json.loads(self.invoke(*define, *fixed, "--json").stdout)
        self.assertEqual(draft["check"][4:], ["--expressions", *fixed])
        self.assertNotIn("object", draft)
        report = json.loads(self.invoke(*check, *fixed, "--out", scalar, "--json").stdout)
        self.assertTrue(report["component"]["accepted"])
        self.assertEqual(report["scope"], "linked-site")
        self.assertEqual(report["specialization"], list(fixed[1::2]))
        self.assertEqual(report["declaration"].encode(), statement)
        self.assertEqual(report["entry_status"], "assumed")
        self.assertEqual(report["function_status"], "open")
        self.assertEqual(report["program_status"], "open")
        self.assertEqual(report["site"]["symbol"], "pel_local_main")
        self.assertEqual(len(report["site"]["inputs"]), 1)
        declaration.write_bytes(statement)
        location.write_text(json.dumps(report["site"]))
        verify = (PEL, "verify", scalar, declaration, "--program", program, "--site", location, "--json")
        replay = json.loads(self.invoke(*verify, "--python").stdout)
        self.assertTrue(replay["accepted"] and replay["python"])
        self.assertEqual(replay["entry_status"], "assumed")
        self.assertEqual(replay["program_status"], "open")
        for wrong in (source, statement.replace(b"row_end, 3", b"row_end, 4")):
            declaration.write_bytes(wrong)
            self.assertFalse(json.loads(self.invoke(*verify, status=1).stdout)["accepted"])
        unavailable = self.invoke(*check, *fixed, "--from-entry", "--json", status=1)
        self.assertFalse(json.loads(unavailable.stdout)["component"]["accepted"])

        program = self.work / "retained"
        keep = ("--keep-call", "main.emit")
        self.invoke(PEL, "build", self.work, *keep, "-o", program)
        self.assertEqual(self.invoke(program, "one", "two").stdout, b"AB")
        declaration.write_bytes(source)
        check = (PEL, "check", self.work, name, "--expressions", "--program", program, *keep)
        report = json.loads(self.invoke(*check, "--out", proof, "--json").stdout)
        self.assertEqual(report["scope"], "linked-site")
        self.assertTrue(report["component"]["accepted"])
        self.assertEqual(report["function_status"], "open")
        self.assertEqual(report["declaration"].encode(), source)
        site = report["site"]
        self.assertEqual(site["symbol"], "pel_local_emit")
        self.assertEqual(set(site["output"]), {"true", "false"})
        location.write_text(json.dumps(site))
        verify = (PEL, "verify", proof, declaration, "--program", program, "--site", location, "--json")
        result = json.loads(self.invoke(*verify, "--python").stdout)
        self.assertTrue(result["accepted"] and result["python"])
        self.assertEqual(result["receipt"], report["component"]["receipt"])
        self.assertEqual(result["entry_status"], "assumed")
        self.assertEqual(result["program_status"], "open")

        entered = self.work / "from_entry"
        checked = json.loads(self.invoke(*check, "--from-entry", "--out", entered, "--json").stdout)
        self.assertEqual(checked["entry_status"], "proved")
        self.assertEqual(checked["caller_status"], "open")
        self.assertEqual(checked["program_status"], "open")
        pinned = dict(site, entry={"inputs": [2], "frame": 0, "equals": {"x1": 3}})
        self.assertEqual(checked["site"], pinned)
        candidates = self.invoke(PEL, "sites", declaration, "--expressions", "--program", program,
                                 "--from-entry", "--json")
        self.assertEqual(json.loads(candidates.stdout)["proposals"], [pinned])
        stronger = (PEL, "verify", entered, declaration, "--program", program, "--site", location, "--json")
        unpinned = json.loads(self.invoke(*stronger, "--from-entry", status=1).stdout)
        self.assertIn("pin the caller inputs", unpinned["reason"])
        location.write_text(json.dumps(pinned))
        self.assertFalse(json.loads(self.invoke(*verify, status=1).stdout)["accepted"])
        replay = json.loads(self.invoke(*stronger, "--python").stdout)
        self.assertTrue(replay["accepted"] and replay["python"])
        self.assertEqual(replay["receipt"]["Predicate"], "entered")
        self.assertEqual(replay["entry_status"], "proved")
        for change in ({"inputs": [0]}, {"inputs": [False]}, {"equals": {"x1": 4}},
                       {"equals": {"x2": 3}}, {"frame": 32}, {"frame": 16}):
            with self.subTest(entry=change):
                location.write_text(json.dumps(dict(pinned, entry=pinned["entry"] | change)))
                self.assertFalse(json.loads(self.invoke(*stronger, status=1).stdout)["accepted"])

        altered = bytearray(program.read_bytes())
        altered[replay["program"]["at"] + 1] ^= 0x40
        wrong, failed = self.work / "other", self.work / "failed"
        wrong.write_bytes(altered)
        location.write_text(json.dumps(dict(pinned, program=identity(wrong)["sha256"])))
        self.invoke(PEL, "check", declaration, "--program", wrong, "--site", location,
                    "--out", failed, "--json", status=1)
        self.assertFalse(failed.exists())

        yes, no = site["output"]["true"], site["output"]["false"]
        for output in ({"true": no, "false": yes}, {"true": no, "false": no},
                       {"true": len(program.read_bytes()), "false": min(yes, no)},
                       {"true": yes, "false": False}, {"one": yes, "false": no}):
            with self.subTest(output=output):
                location.write_text(json.dumps(dict(site, output=output)))
                self.assertFalse(json.loads(self.invoke(*verify, status=1).stdout)["accepted"])

    def test_specialized_predicate_from_a_callers_checked_read(self):
        (self.work / "boundary.pel").write_text("""fn ends(c: usize, slash: usize) -> bool {
    return c == 63 || c == 35 || c == slash;
}
""")
        (self.work / "main.pel").write_text("""use boundary: ends;
use process: argument_count;
use io: read_all, write_all;

fn authority(uri: &[u8], stop: usize) -> error with io {
    if stop >= uri.len() { return 2; }
    if !ends(uri[stop], 47) { return 3; }
    return write_all(1, uri[..stop]);
}

fn main() -> error with io {
    let uri = read_all(0)?;
    return authority(uri, argument_count());
}
""")
        program, claim, bundle = [self.work / n for n in ("parse", "ends.peli", "proof")]
        self.invoke(PEL, "build", self.work, "-o", program)
        for separator in b"/#?:":
            good = separator != 58
            result = self.invoke(program, "-", data=bytes([65, separator]), status=0 if good else 1)
            self.assertEqual(result.stdout, b"A" if good else b"")
        args = ("boundary.ends", "--specialize", "slash=47")
        claim.write_bytes(self.invoke(PEL, "define", self.work, *args).stdout)
        self.assertIn(b"accepts(c, 47)", claim.read_bytes())
        result = self.invoke(PEL, "check", self.work, *args, "--expressions", "--from-entry",
                             "--program", program, "--out", bundle, "--json")
        report = json.loads(result.stdout)
        self.assertEqual(report["entry_status"], "proved")
        self.assertEqual(report["caller_status"], "open")
        self.assertEqual(report["site"]["symbol"], "pel_local_authority")
        sites = self.work / "sites"
        self.invoke(PEL, "sites", claim, "--program", program, "--expressions", "--from-entry", "--out", sites)
        command = (PEL, "verify", bundle, claim, "--site", sites / "0.json", "--program", program,
                   "--from-entry", "--json")
        replay = json.loads(self.invoke(*command, "--python").stdout)
        self.assertTrue(replay["accepted"] and replay["python"])
        self.assertEqual(replay["receipt"], report["component"]["receipt"])
        claim.write_bytes(claim.read_bytes().replace(b"accepts(c, 47)", b"accepts(c, 46)"))
        self.assertFalse(json.loads(self.invoke(*command, status=1).stdout)["accepted"])

    def test_specializing_predicate_inputs(self):
        (self.work / "main.pel").write_text("""struct Rule { minimum: u8, limit: u16 }
fn falls(rule: Rule, n: usize) -> bool {
    return rule.minimum < rule.limit && n < rule.limit;
}
fn accepts(x: usize, y: usize) -> bool {
    return x < y;
}
fn guarded(x: usize, y: usize) -> bool requires x <= 100 {
    return x < y;
}
fn main() -> error {
    let bounds = Rule { minimum: 1, limit: 10 };
    if !falls(bounds, 5) || !accepts(1, 2) || !guarded(2, 3) { return 1; }
    return 0;
}
""")
        define = (PEL, "define", self.work)
        proposal = self.invoke(*define, "main.falls", "--specialize", "rule.minimum=255")
        self.assertIn(b"rule_limit: usize", proposal.stdout)
        self.assertIn(b"requires rule_limit <= 65535", proposal.stdout)
        self.assertIn(b"accepts_record(255, rule_limit, n)", proposal.stdout)
        scalar = self.invoke(*define, "main.accepts", "--specialize", "y=9")
        self.assertIn(b"accepts(x, 9)", scalar.stdout)
        for name, pairs, why in (
            ("falls", ["rule.missing=1"], "field or input"),
            ("falls", ["rule.minimum=256"], "outside"),
            ("falls", ["rule.minimum=1", "rule.minimum=2"], "repeated"),
            ("accepts", ["x=0", "y=1"], "leave"),
            ("accepts", ["x"], "NAME=NUMBER"),
            ("accepts", ["y=-1"], "outside"),
            ("guarded", ["x=0"], "written clauses"),
        ):
            with self.subTest(function=name, pairs=pairs):
                options = [item for pair in pairs for item in ("--specialize", pair)]
                failed = self.invoke(*define, "main." + name, *options, "--json", status=2)
                self.assertIn(why, json.loads(failed.stdout)["reason"])
        self.invoke(PEL, "check", self.work, "main.accepts", "--specialize", "x=4", status=2)

    def test_record_predicate_follows_the_compiled_layout(self):
        types = self.work / "pricing.pel"
        layout = """struct Rate { code: u16, retry: u8, cost: u32 }
struct Invoice { rate: Rate, id: u16, start: usize, stop: usize }
"""
        types.write_text(layout)
        (self.work / "main.pel").write_text("""use pricing: Invoice as Bill, Rate;

const SERVICE: u16 = 0x205;

fn payable(x: Bill) -> bool
    requires x.rate.retry <= 25
{
    if x.rate.code != SERVICE { return false; }
    return x.rate.retry < 4 && x.rate.cost > 0 && x.start < x.stop;
}

fn main() -> error {
    let rate = Rate { code: SERVICE, retry: 3, cost: 55 };
    let row = Bill { rate: rate, id: 9, start: 11, stop: 20 };
    if payable(row) { return 0; }
    return 1;
}
""")
        name = "main.payable"
        selection = (self.work, name, "--exact-result", "--keep-call", name)
        proposal = self.invoke(PEL, "define", *selection).stdout
        self.assertIn(b"pel_local_payable(x: &[u8; 32])", proposal)
        self.assertIn(b"requires x[2] <= 25", proposal)
        self.assertIn(b"x[0: le u16], x[2], x[4: le u32], x[16: le u64], x[24: le u64]", proposal)
        bundle = self.work / "proof"
        proved = json.loads(self.invoke(PEL, "check", *selection, "--out", bundle, "--json").stdout)
        self.assertEqual(proved["program_status"], "open")
        self.assertTrue(proved["component"]["accepted"])
        self.assertEqual(proved["declaration"].encode(), proposal)
        program = self.work / "program"
        self.invoke(PEL, "build", self.work, "--keep-call", name, "-o", program)
        self.assertEqual((bundle / "program").read_bytes(), program.read_bytes())
        self.invoke(program)
        page = self.work / "choice.peli"
        page.write_bytes(proposal)
        receive = (PEL, "verify", bundle, page, "--object", bundle / "component.o", "--program", program, "--json")
        self.assertTrue(json.loads(self.invoke(*receive).stdout)["accepted"])
        for bad in (proposal.replace(b"x[4:", b"x[8:"), proposal.replace(b"<= 25", b"<= 26")):
            page.write_bytes(bad)
            failed = json.loads(self.invoke(*receive, status=1).stdout)
            self.assertFalse(failed["accepted"])
            self.assertNotIn("receipt", failed)
        types.write_text(layout.replace("rate: Rate, id: u16", "id: u16, rate: Rate"))
        moved = self.invoke(PEL, "define", *selection).stdout
        self.assertIn(b"requires x[6] <= 25", moved)
        self.assertIn(b"x[4: le u16], x[6], x[8: le u32]", moved)

    def test_private_predicate_takes_bounded_register_arguments(self):
        (self.work / "main.pel").write_text("""struct Header { kind: u8, serial: u16 }

fn fits(h: Header, limit: u32) -> bool requires limit > 0 {
    return h.kind != 0 && h.serial < limit;
}

fn main() -> error {
    let last = Header { kind: 255, serial: 65535 };
    if !fits(last, 4294967295) || fits(last, 65535) { return 1; }
    if fits(Header { kind: 0, serial: 0 }, 1) { return 2; }
    return 0;
}
""")
        name = "main.fits"
        bundle = self.work / "proof"
        program = self.work / "app"
        self.invoke(PEL, "build", self.work, "--keep-call", name, "-o", program)
        self.invoke(program)
        check = (PEL, "check", self.work, name, "--keep-call", name, "--exact-result")
        report = json.loads(self.invoke(*check, "--out", bundle, "--json").stdout)
        self.assertTrue(report["component"]["accepted"])
        self.assertEqual(report["program_status"], "open")
        self.assertEqual((bundle / "program").read_bytes(), program.read_bytes())
        client = """spec fn accepts_record(k: usize, n: usize, cap: usize) -> bool {
    k != 0 && n < cap
}
fn pel_local_fits(k: usize, n: usize, cap: usize) -> bool
    stack 0
    requires k <= 255, n <= 65535, cap <= 4294967295, cap > 0
    ensures result == accepts_record(k, n, cap);
"""
        page = self.work / "client.peli"
        page.write_text(client)
        verify = (PEL, "verify", bundle, page, "--object", bundle / "component.o", "--program", program, "--json")
        self.assertTrue(json.loads(self.invoke(*verify).stdout)["accepted"])
        for wrong in (client.replace("k <= 255, ", ""), client.replace("n < cap", "n <= cap")):
            page.write_text(wrong)
            denied = json.loads(self.invoke(*verify, status=1).stdout)
            self.assertFalse(denied["accepted"])
            self.assertNotIn("receipt", denied)

    def test_record_predicate_keeps_the_written_claim(self):
        path = self.work / "main.pel"
        source = """struct Limit { lo: usize, hi: usize, bound: usize }

fn valid(l: Limit) -> bool
    ensures result == (l.lo < l.hi && l.hi <= l.bound)
{
    return l.lo < l.hi && l.hi <= l.bound;
}

fn main() -> error {
    if valid(Limit { lo: 0, hi: 3, bound: 4 }) { return 0; }
    return 1;
}
"""
        path.write_text(source)
        check = (PEL, "check", self.work, "main.valid", "--keep-call", "main.valid", "--exact-result", "--json")
        result = json.loads(self.invoke(*check).stdout)
        self.assertTrue(result["component"]["accepted"])
        self.assertIn("result == required_1(l[0], l[1], l[2])", result["declaration"])
        self.assertIn("result == accepts_record(l[0], l[1], l[2])", result["declaration"])
        path.write_text(source.replace("l.hi <= l.bound)", "l.hi < l.bound)"))
        result = json.loads(self.invoke(*check, status=1).stdout)
        self.assertFalse(result["component"]["accepted"])
        self.assertIn("postcondition", result["component"]["reason"])

    def test_record_predicate_guards_helper_arithmetic(self):
        path = self.work / "main.pel"
        source = """struct Batch { items: usize, first: usize, last: usize }

fn groups(n: usize) -> usize requires n <= 4096 {
    return (n + 7) / 8;
}

fn fits(b: Batch) -> bool {
    if b.items > 4096 { return false; }
    return b.first < b.last && groups(b.items) <= b.last - b.first;
}

fn main() -> error {
    if fits(Batch { items: 13, first: 2, last: 5 }) { return 0; }
    return 1;
}
"""
        path.write_text(source)
        define = (PEL, "define", self.work, "main.fits", "--exact-result", "--keep-call", "main.fits")
        text = self.invoke(*define).stdout
        self.assertIn(b"(v_items + 7) / 8 <= v_last - v_first", text)
        self.assertIn(b"b: &[u64; 3]", text)
        self.assertNotIn(b"requires", text)
        for old, new, reason in (
            ("b.items > 4096", "b.items > 4097", b"helper precondition"),
            ("b.first < b.last && ", "", b"subtraction may underflow"),
            ("n + 7", "n + 18446744073709551615", b"addition may overflow"),
        ):
            path.write_text(source.replace(old, new))
            failure = self.invoke(*define, status=2)
            self.assertIn(reason, failure.stderr)
            self.assertFalse(failure.stdout)

    def test_conditional_multiplier_of_an_ordered_span(self):
        (self.work / "main.pel").write_text("""fn width(channels: usize) -> usize {
    if channels <= 2 { return 4; }
    return 16;
}

fn size(start: usize, stop: usize, channels: usize) -> usize
    requires start <= stop, stop <= 65535
{
    return 44 + (stop - start) * width(channels);
}

fn main() -> error {
    if size(10, 20, 1) != 84 || size(3, 3, 6) != 44 { return 1; }
    return 0;
}
""")
        proof = self.work / "proof"
        result = self.invoke(PEL, "check", self.work, "main.size", "--keep-call", "main.size",
                             "--exact-result", "--out", proof, "--json")
        report = json.loads(result.stdout)
        self.assertGreater(report["direct_branches"], 0)
        self.assertIn("result == 44 + (stop - start) * 16", report["declaration"])
        self.assertTrue(report["component"]["accepted"])
        self.assertEqual(report["component"]["receipt"]["Linked"], identity(proof / "program")["sha256"])

    def test_multiple_proofs_use_the_names_of_the_linked_entries(self):
        source = (ROOT / "examples/location/main.pel").read_text()
        source = source.replace("if argument_count()", "if arg_total(argument_count())")
        source += "\npub fn arg_total(n: usize) -> usize { return n; }\n"
        (self.work / "main.pel").write_text(source)
        proof = self.work / "proof"
        result = self.invoke(PEL, "check", self.work, "after", "arg_total", "--exact-result",
                             "--keep-call", "after", "--keep-call", "arg_total", "--out", proof, "--json")
        names = ["pel_body_after", "arg_total"]
        reports = json.loads(result.stdout)["components"]
        self.assertEqual([row["symbol"] for row in reports], names)
        self.assertEqual(sorted(p.name for p in (proof / "symbols").iterdir()), sorted(names))
        rank = self.work / "rank.peli"
        total = self.work / "total.peli"
        rank.write_text("""fn pel_body_after(starts: &[u64], pos: usize) -> usize
    stack 0
    requires forall k in 1..starts.len(): starts[k-1] <= starts[k]
    ensures result <= starts.len(),
            result < starts.len() ==> starts[result] > pos,
            forall j in 0..result: starts[j] <= pos;
""")
        total.write_text("fn arg_total(n: usize) -> usize stack 0 ensures result == n;\n")
        args = (PEL, "verify", proof, rank, total, "--program", proof / "program",
                "--object", proof / "component.o", "--json")
        accepted = json.loads(self.invoke(*args).stdout)
        self.assertTrue(accepted["accepted"])
        self.assertEqual([row["component"]["receipt"]["Symbol"] for row in accepted["components"]], names)
        rank.write_text(rank.read_text().replace("pel_body_after", "after"))
        refused = json.loads(self.invoke(*args, status=1).stdout)
        bad, good = (row["component"] for row in refused["components"])
        self.assertFalse(bad["accepted"])
        self.assertNotIn("receipt", bad)
        self.assertTrue(good["accepted"])

    def test_kept_call_replays_the_actual_entry_after_edits(self):
        source = (ROOT / "examples/location/main.pel").read_text()
        changed = source.replace("starts[j] < starts[j - 1]", "starts[j] == starts[j - 1]")
        path = self.work / "main.pel"
        path.write_text(source)
        command = [PEL, "check", self.work, "after", "--keep-call", "after", "--exact-result", "--requests"]
        with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, cwd=self.work) as child:
            def check(ticket, body, target):
                path.write_text(body)
                child.stdin.write(json.dumps({"id": ticket}).encode() + b"\n")
                child.stdin.flush()
                self.assertTrue(select.select([child.stdout], [], [], 90)[0])
                report = json.loads(child.stdout.readline())
                self.assertEqual(report["id"], ticket)
                self.assertEqual(report["inputs"][str(path)], identity(path)["sha256"])
                self.assertEqual(report["program_status"], "open")
                self.assertEqual(report["symbol"], target)
                self.assertEqual(report["direct_branches"], 1)
                self.assertTrue(report["declaration"].startswith(f"fn {target}("))
                part = report["component"]
                self.assertTrue(part["accepted"], report)
                self.assertEqual(part["receipt"]["Symbol"], target)
                self.assertEqual(part["object"]["name"], target)
                self.assertEqual(part["program"]["name"], target)
                return part

            try:
                first = check(1, source, "pel_body_after")
                ordinary = check(2, changed, "after")
                self.assertFalse(ordinary["proof_reused"])
                restored = check(3, source, "pel_body_after")
                for field in ("Image", "Interface", "Linked"):
                    self.assertNotEqual(first["receipt"][field], ordinary["receipt"][field])
                    self.assertEqual(first["receipt"][field], restored["receipt"][field])
                child.stdin.close()
                self.assertEqual(child.wait(timeout=30), 0)
            finally:
                if child.poll() is None:
                    child.terminate()

    def test_a_helper_edit_changes_the_linked_caller_and_its_claim(self):
        helper = self.work / "fields.pel"
        source = """fn get(data: &[u8], offset: usize) -> (usize, error) {
    return (data[offset: le u16], 0);
}
"""
        helper.write_text(source)
        main = self.work / "main.pel"
        main.write_text("""use fields: get;

pub fn total(data: &[u8]) -> (usize, error) {
    let a = get(data, 0)?;
    let b = get(data, 2)?;
    return (a + b, 0);
}

fn main() -> error {
    if total("abcd")? != 50884 { return 1; }
    return 0;
}
""")
        expected = """fn total(data: &[u8]) -> (usize, error)
    stack 0
    ensures data.len() < 2 ==> result.0 == 0 && result.1 == 34,
        data.len() >= 2 && data.len() < 4 ==> result.0 == 0 && result.1 == 34,
        data.len() >= 2 && data.len() >= 4 ==> result.0 == data[0: le u16] + data[2: le u16] && result.1 == 0;
"""
        local = self.invoke(PEL, "define", self.work, "fields.get", "--exact-result")
        self.assertIn(b"result.1 == 34", local.stdout)
        self.invoke(PEL, "define", self.work, "main.main", "--exact-result", status=2)
        command = [PEL, "check", self.work, "total", "--keep-call", "total", "--exact-result"]
        with subprocess.Popen([*command, "--requests"], cwd=self.work,
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE) as child:
            def ask(ticket, body, declaration):
                before = helper.stat()
                helper.write_text(body)
                os.utime(helper, ns=(before.st_atime_ns, before.st_mtime_ns))
                child.stdin.write(json.dumps({"id": ticket}).encode() + b"\n")
                child.stdin.flush()
                self.assertTrue(select.select([child.stdout], [], [], 90)[0])
                reply = json.loads(child.stdout.readline())
                self.assertEqual(reply["id"], ticket)
                self.assertEqual(reply["inputs"][str(helper)], identity(helper)["sha256"])
                self.assertEqual(reply["inputs"][str(main)], identity(main)["sha256"])
                self.assertEqual(reply["program_status"], "open")
                self.assertEqual(reply["declaration"], declaration)
                self.assertEqual(reply["direct_branches"], 1)
                part = reply["component"]
                self.assertTrue(part["accepted"], part)
                return part

            try:
                first = ask(1, source, expected)
                changed = ask(2, source.replace("le u16", "be u16"), expected.replace("le u16", "be u16"))
                self.assertFalse(changed["proof_reused"])
                restored = ask(3, source, expected)
                for field in ("Image", "Interface", "Linked"):
                    self.assertNotEqual(first["receipt"][field], changed["receipt"][field])
                    self.assertEqual(first["receipt"][field], restored["receipt"][field])
                child.stdin.close()
                self.assertEqual(child.wait(timeout=30), 0)
            finally:
                if child.poll() is None:
                    child.terminate()

    def test_inspection_uses_the_project_claim_without_a_link_or_proof(self):
        directory = self.work / "read module"
        directory.mkdir()
        main = directory / "main.pel"
        helper = directory / "amount.pel"
        main.write_text("use amount: used;\nfn main() -> error {return used(9);}\n")
        helper.write_text("""pub fn used(n: usize) -> usize
    requires n > 0
    ensures result < n
{ return n - 1; }
""")
        tools = self.work / "only-python"
        tools.mkdir()
        (tools / "python3").symlink_to(sys.executable)
        cache = self.work / "inspected"
        env = dict(os.environ, PATH=str(tools), PEL_CACHE=str(cache))
        options = ["--exact-result", "--without-search"]
        definition = self.invoke(PEL, "define", directory.name, "used", *options, env=env)
        self.assertIn(b"No proof checked", definition.stderr)
        self.assertIn(b"pel check 'read module' used --exact-result --without-search", definition.stderr)
        self.assertIn(b"result == n - 1", definition.stdout)
        report = json.loads(self.invoke(PEL, "goals", main, "used", *options, "--json", status=1, env=env).stdout)
        self.assertEqual(report["status"], "pending")
        self.assertFalse(report["verified"])
        self.assertNotIn("receipt", report)
        self.assertEqual(report["program_status"], "open")
        self.assertEqual(report["declaration"], definition.stdout.decode())
        self.assertEqual(report["inputs"][str(helper)], identity(helper)["sha256"])
        self.assertIn("n > 0", report["assumptions"])
        self.assertIn("result == n - 1", [g["need"] for g in report["goals"]])
        self.assertFalse(cache.exists())
        check = json.loads(self.invoke(PEL, "check", main, "used", *options, "--json").stdout)
        self.assertTrue(check["component"]["accepted"])
        self.assertEqual(check["declaration"], report["declaration"])
        self.assertEqual(check["component"]["object"], report["object"])

    def test_result_declaration_preserves_snapshot_as_a_parameter(self):
        (self.work / "main.pel").write_text("""pub fn after(points: &[usize], snapshot: usize) -> usize
    requires forall k in 1..points.len(): points[k - 1] <= points[k]
{
    for i in 0..points.len() {
        if points[i] > snapshot { return i; }
    }
    return points.len();
}
fn main() -> error {
    let mut points = local_array[usize](1);
    return after(points, 0);
}
""")
        claim = self.invoke(PEL, "define", self.work, "after", "--exact-result").stdout
        self.assertIn(b"snapshot: usize", claim)
        self.assertIn(b"points[result] > snapshot", claim)
        self.assertIn(b"points[j] <= snapshot", claim)

    def test_project_inspection_handles_missing_claims_and_rejects_bad_inputs(self):
        root = ROOT / "examples/records"
        for command in ("define", "goals"):
            ask = (PEL, command, root, "delimiter")
            error = self.invoke(*ask, status=2)
            self.assertIn(b"--exact-result", error.stderr + error.stdout)
            self.assertNotIn(b"Errno", error.stderr + error.stdout)
            status = 0 if command == "define" else 1
            report = json.loads(self.invoke(*ask, "--json", "--exact-result", status=status).stdout)
            self.assertIn("forall j in start..result", report["declaration"])
            self.assertFalse(report["verified"])
            self.assertEqual(report["symbol"], "delimiter")
            unknown = json.loads(self.invoke(PEL, command, root, "record", "--json", status=2).stdout)
            self.assertIn("no public function", unknown["reason"])
            self.assertNotIn("declaration", unknown)
            self.assertFalse(unknown["verified"])
            for file, symbol in [(self.work, "foo"), (root, "main"), (root, "bad-name")]:
                rejected = self.invoke(PEL, command, file, symbol, status=2)
                self.assertNotIn(b"Errno", rejected.stderr)
                self.assertNotIn(b"Traceback", rejected.stderr)
        self.invoke(PEL, "define", root, status=2)
        self.invoke(PEL, "define", root, "delimiter", "--executable", status=2)
        self.invoke(PEL, "goals", root, "delimiter", "--seconds", "30", status=2)

    def test_inspection_reports_an_object_barrier_with_the_declaration(self):
        (self.work / "main.pel").write_text("""pub fn inc(n: usize) -> usize {return n.wrapping_add(1);}
pub fn advance(n: usize) -> usize ensures result == n.wrapping_add(1) {return inc(n);}
fn main() -> error {return advance(0);}
""")
        options = [".", "advance", "--without-search"]
        definition = self.invoke(PEL, "define", *options)
        self.assertIn(b"Object check blocked", definition.stderr)
        self.assertIn(b"result == n.wrapping_add(1)", definition.stdout)
        report = json.loads(self.invoke(PEL, "goals", *options, "--json", status=1).stdout)
        self.assertIn("relocation", report["object_issue"])
        self.assertEqual(report["declaration"], definition.stdout.decode())
        self.assertNotIn("object", report)
        self.assertFalse(report["verified"])

    def test_project_inspection_keeps_standalone_source_selection(self):
        helper = self.work / "old.pel"
        helper.write_text("pub fn value(n: usize) -> usize {return n;}\n")
        original = self.invoke(PEL, "define", helper, "value").stdout
        (self.work / "main.pel").write_text("""pub fn value(n: usize) -> usize ensures result == 5 {return 4;}
fn main() -> error {return value(0);}
""")
        self.assertEqual(self.invoke(PEL, "define", helper, "value").stdout, original)
        error = self.invoke(PEL, "define", helper, "value", "--exact-result", status=2)
        self.assertIn(f"pel define {self.work} old.value --exact-result".encode(), error.stderr)
        self.assertNotIn(f"pel define {self.work} value".encode(), error.stderr)
        report = json.loads(self.invoke(PEL, "goals", ".", "value", "--json", status=1).stdout)
        self.assertFalse(report["verified"])
        self.assertIn("result == 5", report["declaration"])
        self.assertNotIn("accepted", report)
        helper.write_text("use missing: value;\n")
        for command in ("define", "goals"):
            rejected = self.invoke(PEL, command, helper.name, "value", status=2)
            self.assertIn(f"pel {command} . old.value".encode(), rejected.stderr + rejected.stdout)
            self.assertNotIn(f"pel {command} . value".encode(), rejected.stderr + rejected.stdout)

    def test_project_goals_follow_changed_imports(self):
        source = self.work / "main.pel"
        source.write_text("use part: word;\nfn main() -> error {return word(0);}\n")
        part = self.work / "part.pel"
        part.write_text("pub fn word(n: usize) -> usize {return n;}\n")
        command = [PEL, "goals", self.work, "word", "--exact-result", "--json"]
        with self.watching(*command) as edit:
            first = json.loads(edit())
            broken = json.loads(edit(part, "pub fn word("))
            last = json.loads(edit(part, "pub fn word(n: usize) -> usize {return n | 3;}\n"))
        self.assertEqual(broken["status"], "unavailable")
        self.assertNotIn("declaration", broken)
        self.assertNotEqual(first["declaration"], last["declaration"])
        self.assertNotEqual(first["inputs"], last["inputs"])
        self.assertEqual(last, json.loads(self.invoke(*command, status=1).stdout))

    def assert_edits(self, path, edits, *options):
        command = [PEL, "check", "--types", path, *options]
        with self.watching(*command) as edit:
            for source, text, status in edits:
                actual = edit(source, text)
                fresh = self.invoke(*command, status=status)
                self.assertEqual(actual, fresh.stdout + fresh.stderr, source)

    def assert_fresh(self, result, *args):
        fresh = self.work / "fresh"
        self.invoke(PEL, "build", *args, "-o", fresh)

        def instructions(path):
            return [(name, data[lo:hi]) for _, data, name, lo, hi, _ in objects.rows(path)]

        code = instructions(result)
        self.assertTrue(code)
        self.assertEqual(code, instructions(fresh))

    def test_edit_during_link_and_immediate_undo(self):
        app = self.work / "main.pel"
        frame = self.work / "frame"
        original = "fn main() -> error { return 0; }"
        app.write_text(original)
        command = [application.compiler(), "watch-build", app, ROOT / "lib", application.SYSTEM, frame]
        with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as server:
            self.assertEqual(application.request(server, b"?")[0], b"built")
            code = (frame / "unit.o").read_bytes()
            self.assertIn(os.fsencode(app), application.request(server, b"@")[1].split(b"\0"))
            app.write_text(original.replace("0", "1"))
            self.assertEqual(application.request(server, b"!"), (b"dirty", ""))
            shutil.rmtree(frame)
            app.write_text(original)
            self.assertEqual(application.request(server, b"?")[0], b"built")
            self.assertEqual(code, (frame / "unit.o").read_bytes())
            self.assertEqual(application.request(server, b"!"), (b"same", ""))
            self.assertEqual(application.request(server, b"?"), (b"same", ""))
        self.assertEqual(server.returncode, 0)

    def test_build_watch_components_and_errors(self):
        packet = self.work / "packet"
        shutil.copytree(ROOT / "examples/packet", packet)
        body = packet / "load16.pel"
        policy = packet / "load16.peli"
        version = body.read_text()
        declaration = policy.read_text()
        out = self.work / "decode"
        frame = b"\3\0abc"
        with self.watching(PEL, "build", packet, "-o", out) as edit:
            self.assertIn(b"machine obligations open", edit())
            self.assertEqual(self.invoke(out, data=frame).stdout, b"abc")
            self.assert_fresh(out, packet)
            original = identity(out)
            self.assertNotIn(b"wrote ", edit(policy, None))
            self.assertEqual(identity(out), original)
            self.assertIn(b"wrote ", edit(policy, declaration))
            self.assertRegex(edit(body, "impl load16 { return 0; }"), rb"reused [1-9][0-9]* of")
            self.invoke(out, data=frame, status=1)
            self.assert_fresh(out, packet)
            previous = identity(out)
            self.assertNotIn(b"wrote ", edit(body, "impl load16 { return true; }"))
            self.assertEqual(identity(out), previous)
            self.assertIn(b"wrote ", edit(body, version))
            self.assertEqual(self.invoke(out, data=frame).stdout, b"abc")
        for option in ("--objects", "--obligations"):
            self.invoke(PEL, "build", packet, "--watch", option, out, status=2)
        self.invoke(PEL, "build", packet, "--watch", "-o", body, status=2)
        self.assertEqual(body.read_text(), version)

    def test_build_watch_replaced_object(self):
        packet = self.work / "packet"
        shutil.copytree(ROOT / "examples/packet", packet)
        body = packet / "load16.pel"
        policy = packet / "load16.peli"
        code = self.work / "reader.o"
        alternate = self.work / "second.o"
        out = self.work / "decode"
        frame = b"\3\0abc"
        self.invoke(PEL, "build", body, "--contract", policy, "--library", "-o", code)
        body.write_text("impl load16 { return 0; }")
        self.invoke(PEL, "build", body, "--contract", policy, "--library", "-o", alternate)
        args = [packet, "--link", policy, code]
        with self.watching(PEL, "build", *args, "-o", out) as edit:
            self.assertIn(b"wrote ", edit())
            self.assertEqual(self.invoke(out, data=frame).stdout, b"abc")
            original = identity(out)
            self.assertIn(b"link failed", edit(code, b"not an object"))
            self.assertEqual(identity(out), original)
            self.assertIn(b"wrote ", edit(code, alternate.read_bytes()))
            self.invoke(out, data=frame, status=1)
            self.assert_fresh(out, *args)

    def test_no_result_calls_and_entry(self):
        app = self.work / "main.pel"
        host = self.work / "host.c"
        host.write_text("""#include <stdio.h>
void pel_host_report(const uint8_t *data, uint64_t n) {
    fwrite(data, 1, n, stdout);
}
""")
        app.write_text("""extern fn report(data: &[u8]) with io;
fn emit(values: &[u8]) with io {
    if values.len() == 0 { return; }
    report(values);
}
fn main() with io {
    let output = fn emit;
    output("");
    return output("ok");
}
""")
        for mode in ([], ["--without-search"]):
            out = self.work / ("ordinary" if mode else "optimized")
            report = out.with_suffix(".json")
            self.invoke(PEL, "build", app, *mode, "--host", host, "--obligations", report, "-o", out)
            self.assertEqual(self.invoke(out).stdout, b"ok")
            record = json.loads(report.read_text())
            self.assertEqual(record["functions"]["pel_local.main"]["status"], "open")
            self.assertEqual(record["executable"], identity(out))
        app.write_text("fn main() { return 0; }")
        failed = self.invoke(PEL, "check", "--types", app, status=1)
        self.assertIn(b"wrong return shape", failed.stderr)

    def test_reachable_native_calls(self):
        app = self.work / "main.pel"
        source = """seal {
    private unsafe extern "C" fn getpid() -> u32 with io;
    private extern fn unavailable() -> error with io;
    fn unused() -> error with io { unavailable()?; return 0; }
    fn status() -> usize with io { return RESULT; }
}
fn main() -> error with io { return status(); }
"""
        initial = source.replace("RESULT", "0")
        app.write_text(initial)
        out = self.work / "program"
        with self.watching(PEL, "build", app, "-o", out) as edit:
            self.assertIn(b"wrote ", edit())
            self.invoke(out)
            self.assert_fresh(out, app)
            self.assertIn(b"wrote ", edit(app, source.replace("RESULT", "getpid()")))
            self.invoke(out, status=1)
            self.assert_fresh(out, app)
            self.assertIn(b"wrote ", edit(app, initial))
            self.invoke(out)
            self.assert_fresh(out, app)
        checked = self.invoke(PEL, "check", "--types", "--json", app)
        self.assertFalse(any(f["kind"] == "host" for f in json.loads(checked.stdout)["functions"].values()))

    def test_target_modules(self):
        app = self.work / "main.pel"
        app.write_text("use config: code; fn main() -> error { return code(); }")
        sources = {osname: self.work / f"config.{osname}.pel" for osname in ("linux", "macos")}
        chosen = sources[application.SYSTEM]
        shared = self.work / "config.pel"
        body = "fn code() -> usize { return 0; }"
        for path in sources.values():
            path.write_text(body if path == chosen else "invalid on this target")
        out = self.work / "program"
        report = self.work / "open.json"
        self.invoke(PEL, "build", app, "-o", out, "--obligations", report)
        inputs = json.loads(report.read_text())["inputs"]
        self.assertEqual(inputs, {app.name: identity(app), chosen.name: identity(chosen)})
        with self.watching(PEL, "build", app, "-o", out) as edit:
            self.assertIn(b"wrote ", edit())
            self.invoke(out)
            self.assertIn(b"wrote ", edit(chosen, body.replace("0", "1")))
            self.invoke(out, status=1)
            self.assert_fresh(out, app)
            self.assertIn(b"ambiguous module", edit(shared, body))
            self.invoke(out, status=1)
            self.assertIn(b"wrote ", edit(chosen, None))
            self.invoke(out)
            self.assert_fresh(out, app)
        for path in [shared, *sources.values()]:
            self.invoke(PEL, "build", app, "-o", path, status=2)
        self.assertEqual(shared.read_text(), body)
        self.assertFalse(chosen.exists())

    def test_two_applications_share_one_tree_of_modules(self):
        shared, helpers, pack, query = (self.work / n for n in ("shared code", "extra", "pack", "query"))
        for folder in (shared, helpers, pack, query):
            folder.mkdir()
        codec = shared / "codec.pel"
        codec.write_text("""use numbers: limit;
fn amount(value: usize) -> usize { return limit(value); }
""")
        chosen = helpers / f"numbers.{application.SYSTEM}.pel"
        chosen.write_text("fn limit(n: usize) -> usize { if n < 5 { return n; } return 5; }")
        for project, sample, expected in ((pack, 7, 5), (query, 4, 4)):
            manifest = project / "pel.paths"
            manifest.write_bytes(b"../shared code\r\n\n../extra\n")
            entry = project / "main.pel"
            entry.write_text(f"""use codec: amount as calculate;
fn main() -> error {{ if calculate({sample}) != {expected} {{ return 2; }} return 0; }}
""")
            program, report = project / "output", project / "open.json"
            self.invoke(PEL, "check", project, "--types")
            self.invoke(PEL, "build", project, "-o", program, "--obligations", report)
            self.invoke(program)
            inputs = json.loads(report.read_text())["inputs"]
            self.assertEqual(inputs, {p.name: identity(p) for p in (entry, manifest, codec, chosen)})
            self.invoke(PEL, "run", project, "--without-search")
        for path in (manifest, codec, chosen, shared / "numbers.pel", helpers / "codec.peli"):
            with self.subTest(path=path):
                before = path.read_bytes() if path.exists() else None
                self.invoke(PEL, "build", query, "-o", path, status=2)
                self.assertEqual(path.read_bytes() if path.exists() else None, before)
        duplicate = helpers / "codec.pel"
        duplicate.write_bytes(codec.read_bytes())
        failed = self.invoke(PEL, "check", pack, "--types", status=1)
        self.assertIn(b"ambiguous module 'codec'", failed.stderr)
        self.assertIn(b"shared code", failed.stderr)
        self.assertIn(b"extra", failed.stderr)

    def test_module_directories_are_relative_unique_and_unambiguous(self):
        entry = self.work / "main.pel"
        entry.write_text("fn main() -> error { return 0; }")
        imports = self.work / "pel.paths"
        more = self.work / "lib"
        more.mkdir()
        out = self.work / "result"
        for data, message in [
            (b"\xff", b"UTF-8"),
            (b"\nno such folder\n", b"pel.paths:2:"),
            (b".\n", b"repeated module directory"),
            (b"lib\n ./lib/ \n", b"repeated module directory"),
            (b"main.pel\n", b"module directory"),
            (b"lib\x00here\n", b"relative directory"),
            (str(more).encode(), b"relative directory"),
        ]:
            with self.subTest(data=data):
                imports.write_bytes(data)
                error = self.invoke(PEL, "build", "main.pel", "-o", out, status=1)
                self.assertIn(message, error.stderr)
                self.assertFalse(out.exists())
        imports.write_bytes(b"   \n lib \n")
        self.invoke(PEL, "run", "main.pel")
        entry.write_text("use vector: Vector; fn main() -> error { return 0; }")
        (more / "vector.pel").write_text("struct Vector { n: usize }")
        denied = self.invoke(PEL, "check", entry, "--types", status=1)
        self.assertIn(b"both a standard module and a local file", denied.stderr)

    def test_watch_tracks_module_paths_and_competing_sources(self):
        project, first, second = (self.work / n for n in ("app", "current", "next"))
        for folder in (project, first, second):
            folder.mkdir()
        out = self.work / "output"
        entry = project / "main.pel"
        entry.write_text("use value: code; fn main() -> error { return code(); }")
        manifest, shared = project / "pel.paths", first / "value.pel"
        body = "fn code() -> usize { return 0; }"
        shared.write_text(body)
        (second / shared.name).write_text(body.replace("0", "1"))
        with self.watching(PEL, "build", project, "-o", out) as edit:
            self.assertIn(b"value.pel", edit())
            self.assertIn(b"wrote ", edit(manifest, "../current\n"))
            self.invoke(out)
            self.assertIn(b"wrote ", edit(manifest, "../next\n"))
            self.invoke(out, status=1)
            self.assert_fresh(out, project)
            self.assertIn(b"ambiguous module", edit(manifest, "../next\n../current\n"))
            self.invoke(out, status=1)
            self.assertIn(b"wrote ", edit(shared, None))
            self.assertIn(b"ambiguous module", edit(project / shared.name, body))
            self.assertIn(b"wrote ", edit(manifest, None))
            self.invoke(out)
            self.assert_fresh(out, project)
        self.invoke(PEL, "build", project, "-o", manifest, status=2)
        self.assertFalse(manifest.exists())

    def test_shared_module_and_policy_use_the_same_directory(self):
        app = self.work / "packet"
        shutil.copytree(ROOT / "examples/packet", app)
        shared = self.work / "shared"
        shared.mkdir()
        (app / "pel.paths").write_text("../shared\n")
        for name in ("load16.pel", "load16.peli"):
            (app / name).rename(shared / name)
        out = self.work / "decoder"
        self.invoke(PEL, "build", app, "-o", out)
        self.assertEqual(self.invoke(out, data=b"\x03\x00abc").stdout, b"abc")
        (shared / "load16.peli").rename(app / "load16.peli")
        self.invoke(PEL, "build", app, "-o", out, status=1)

    def test_target_component_uses_the_shared_declaration(self):
        packet = self.work / "decoder"
        shutil.copytree(ROOT / "examples/packet", packet)
        body = packet / f"load16.{application.SYSTEM}.pel"
        (packet / "load16.pel").rename(body)
        policy = packet / "load16.peli"
        out = self.work / "decode"
        report = self.work / "open.json"
        self.invoke(PEL, "build", packet, "-o", out, "--obligations", report)
        inputs = json.loads(report.read_text())["inputs"]
        self.assertEqual(inputs[body.name], identity(body))
        self.assertEqual(inputs[policy.name], identity(policy))
        self.assertEqual(self.invoke(out, data=b"\3\0abc").stdout, b"abc")
        policy.rename(body.with_suffix(".peli"))
        self.invoke(PEL, "build", packet, "-o", out, status=1)

    def test_build_watch_native_symbol(self):
        app = self.work / "main.pel"
        source = r"""unsafe extern "C" fn compare(a:ptr &[u8], b:ptr &[u8], n:usize) -> u32 with io = "memcmp";
fn main() -> error with io {
    if compare("a\0b", "a\0c", 3) == 0 { return 1; }
    return 0;
}
"""
        app.write_text(source)
        out = self.work / "program"
        with self.watching(PEL, "build", app, "-o", out) as edit:
            self.assertIn(b"wrote ", edit())
            self.invoke(out)
            self.assert_fresh(out, app)
            self.assertIn(b"wrote ", edit(app, source.replace("memcmp", "strncmp")))
            self.invoke(out, status=1)
            self.assert_fresh(out, app)
            self.assertIn(b"wrote ", edit(app, source))
            self.invoke(out)
            self.assert_fresh(out, app)
        functions = json.loads(self.invoke(PEL, "check", "--types", "--json", app).stdout)["functions"]
        self.assertEqual(functions["memcmp"], {"abi": "C", "pointer_args": [0, 1],
                                               "kind": "host", "calls": [], "status": "open"})
        self.assertIn("memcmp", functions["pel_local.main"]["calls"])

    def test_build_watch_host(self):
        app = self.work / "main.pel"
        host = self.work / "host.c"
        app.write_text("""seal {
    private extern fn respond() -> error with io;
    fn call() -> error with io { respond()?; return 0; }
}
fn main() -> error with io { call()?; return 0; }""")
        source = "uint64_t pel_host_respond(void) { return 0; }"
        host.write_text(source)
        out = self.work / "program"
        args = [app, "--host", host]
        with self.watching(PEL, "build", *args, "-o", out) as edit:
            self.assertIn(b"wrote ", edit())
            self.invoke(out)
            previous = identity(out)
            self.assertNotIn(b"wrote ", edit(host, None))
            self.assertEqual(identity(out), previous)
            self.assertIn(b"wrote ", edit(host, source.replace("0;", "1;")))
            self.invoke(out, status=1)
            self.assert_fresh(out, *args)

    def test_component_feedback(self):
        packet = self.work / "packet"
        shutil.copytree(ROOT / "examples/packet", packet)
        body = packet / "load16.pel"
        policy = packet / "load16.peli"
        main = packet / "main.pel"
        original = body.read_text()
        page = policy.read_text()
        command = [PEL, "check", packet, "--component", "load16", "--json"]
        with self.watching(*command, timeout=90) as edit:
            def check(*change, accepted=True, reused=False):
                report = json.loads(edit(*change))
                self.assertEqual(report["scope"], "component")
                self.assertEqual(report["program_status"], "open")
                answer = report["component"]
                self.assertEqual(answer["accepted"], accepted, answer)
                if not accepted:
                    self.assertNotIn("receipt", answer)
                    return answer["reason"]
                receipt = answer["receipt"]
                self.assertEqual(answer["proof_reused"], reused)
                self.assertEqual(receipt["Symbol"], "load16")
                self.assertEqual(receipt["Interface"], identity(policy)["sha256"])
                self.assertEqual(receipt["Linked"], answer["program"]["sha256"])
                return receipt

            first = check()
            spaced = check(body, "  " + original, reused=True)
            self.assertEqual(first["Linked"], spaced["Linked"])
            revised = check(policy, page + "\n")
            self.assertEqual(first["Image"], revised["Image"])
            self.assertNotEqual(first["Interface"], revised["Interface"])
            caller = check(main, main.read_text().replace("return 0;", "return 1;"), reused=True)
            self.assertNotEqual(first["Linked"], caller["Linked"])
            self.assertEqual(first["Image"], caller["Image"])
            self.assertIn("postcondition", check(body, "impl load16 { return 0; }", accepted=False))
            self.assertEqual(check(body, original)["Image"], first["Image"])
            self.assertIn("postcondition", check(policy, page.replace("le u16", "be u16"), accepted=False))
            changed = check(body, original.replace("le u16", "be u16"))
            self.assertNotEqual(first["Image"], changed["Image"])
            self.assertIn("no linked component", check(main, "fn main() -> error { return 0; }", accepted=False))
        self.invoke(*command, "--types", status=2)
        self.invoke(*command, "--watch", "--out", self.work / "proof", status=2)

    def test_contract_edits_preserve_the_authored_result(self):
        path = self.work / "main.pel"
        program = self.work / "app"
        source = """pub fn offset(x: usize, n: usize) -> usize
    requires x <= n
    ensures x <= result, result <= n
{
    return n;
}
fn main() -> error {
    if offset(1, 2) == 2 { return 0; }
    return 1;
}
"""
        interval = "x <= result, result <= n"
        path.write_text(source)
        report = json.loads(self.invoke(PEL, "check", self.work, "--types", "--json").stdout)
        self.assertFalse(report["proved"])
        self.assertEqual(report["functions"]["offset"]["status"], "open")
        self.assertNotIn("choices", report["functions"]["offset"])

        def run(status):
            self.invoke(PEL, "build", self.work, "-o", program)
            self.invoke(program, status=status)

        run(0)
        with self.watching(PEL, "check", self.work, "offset", "--json", timeout=90) as edit:
            def check(*args):
                component = json.loads(edit(*args))["component"]
                self.assertTrue(component["accepted"], component)
                return component["receipt"]

            first = check()
            same = check(path, source.replace(interval, "result == n"))
            self.assertNotEqual(first["Interface"], same["Interface"])
            wrong = source.replace(interval, "result == x")
            refused = json.loads(edit(path, wrong))["component"]
            self.assertFalse(refused["accepted"], refused)
            self.assertNotIn("receipt", refused)
            run(0)
            changed = check(path, source.replace("return n;", "return x;"))
            self.assertEqual(first["Interface"], changed["Interface"])
            self.assertNotEqual(first["Image"], changed["Image"])
            run(1)
            restored = check(path, source)
            self.assertEqual(first["Image"], restored["Image"])
            run(0)

    def test_optimized_returns_in_one_checked_program(self):
        path = self.work / "main.pel"
        source = """pub fn remaining(free: usize, used: usize, size: usize) -> usize
    requires used <= size, free == size - used
    ensures result == free
{
    return size - used;
}

pub fn finish(start: usize, end: usize) -> usize
    requires start <= end
    ensures result == end
{
    let length = end - start;
    return start + length;
}

fn main() -> error {
    if remaining(6, 3, 9) != 6 { return 1; }
    if finish(3, 9) != 9 { return 2; }
    return 0;
}
"""
        path.write_text(source)
        target = self.work / "proofs"
        names = ["remaining", "finish"]
        command = [PEL, "check", self.work, *names, "--json"]
        group = json.loads(self.invoke(*command, "--out", target, "--python").stdout)
        self.assertEqual(group["program_status"], "open")
        (target / "program").chmod(0o700)
        self.invoke(target / "program")
        linked = sha256((target / "program").read_bytes()).hexdigest()
        for name, row in zip(names, group["components"], strict=True):
            self.assertEqual(row["symbol"], name)
            component = row["component"]
            receipt = component["receipt"]
            self.assertTrue(receipt["OK"] and receipt["Python"])
            self.assertEqual(receipt["PythonModelHits"], 5)
            self.assertEqual(receipt["Linked"], linked)
            image = (target / "symbols" / name / "body.bin").read_bytes()
            self.assertEqual(receipt["Image"], sha256(image).hexdigest())
        path.write_text(source.replace("result == free", "result == used"))
        rejected = json.loads(self.invoke(*command, status=1).stdout)
        first, other = rejected["components"]
        self.assertFalse(first["component"]["accepted"])
        self.assertNotIn("receipt", first["component"])
        self.assertTrue(other["component"]["accepted"])
        program = self.work / "program"
        self.invoke(PEL, "build", self.work, "-o", program)
        self.invoke(program)

    def test_result_projection_follows_the_body_across_rebuilds(self):
        path = self.work / "main.pel"
        text = """pub fn offset(a: usize, b: usize) -> usize
    requires a <= b
    ensures a <= result, result <= b
{
    return b;
}

pub fn next(index: usize, limit: usize) -> usize {
    if index >= limit { return limit; }
    return index + 1;
}

fn main() -> error {
    if next(offset(2, 8), 10) == 9 { return 0; }
    return 1;
}
"""
        path.write_text(text)
        command = [PEL, "check", self.work, "offset", "next", "--exact-result", "--json"]
        bundle = self.work / "proof"
        results = json.loads(self.invoke(*command, "--out", bundle).stdout)["components"]
        first, second = results
        for report in results:
            self.assertTrue(report["exact_result"])
            self.assertTrue(report["component"]["accepted"])
            self.assertEqual(report["program_status"], "open")
        self.assertIn("result == b", first["declaration"])
        self.assertIn("index < limit ==> result == index + 1", second["declaration"])
        self.assertIn("index + 1 <= 18446744073709551615", second["declaration"])
        declarations = [bundle / "symbols" / name / "contract.peli" for name in ("offset", "next")]
        verify = [PEL, "verify", bundle, *declarations, "--object", bundle / "component.o",
                  "--program", bundle / "program", "--json"]
        replay = json.loads(self.invoke(*verify, "--python").stdout)
        self.assertTrue(replay["accepted"])
        for before, after in zip(results, replay["components"], strict=True):
            saved = before["component"]["receipt"]
            seen = after["component"]["receipt"]
            self.assertTrue(seen["Python"])
            for key in ("Image", "Linked", "Interface", "Steps"):
                self.assertEqual(saved[key], seen[key])
        path.write_text(text.replace("return b;", "return a;"))
        changed = json.loads(self.invoke(*command).stdout)["components"][0]
        self.assertIn("result == a", changed["declaration"])
        wrong = self.work / "other.peli"
        wrong.write_text(changed["declaration"])
        verify[3] = wrong
        rejected = json.loads(self.invoke(*verify, status=1).stdout)
        self.assertFalse(rejected["accepted"])
        self.assertFalse(rejected["components"][0]["component"]["accepted"])
        self.assertTrue(rejected["components"][1]["component"]["accepted"])
        self.invoke(PEL, "check", self.work, "--exact-result", status=2)
        for extra in [("--stack-bytes", "0"), ("--stack-bytes", "16"), ("--prefixes",), ("--infer-stack",)]:
            self.invoke(*command, *extra, status=2)
        with self.watching(PEL, "check", self.work, "offset", "--exact-result", "--json", timeout=90) as edit:
            left = json.loads(edit())
            right = json.loads(edit(path, text))
            for live, rebuilt in [(left, changed), (right, first)]:
                self.assertEqual(live["declaration"], rebuilt["declaration"])
                self.assertTrue(live["component"]["accepted"])
                self.assertEqual(live["component"]["receipt"]["Interface"], rebuilt["component"]["receipt"]["Interface"])

    def test_proposals_use_the_supplied_policy_without_consuming_an_edit(self):
        path = self.work / "main.pel"
        path.write_text("fn main() -> error { return 0; }\n")
        command = [application.compiler(), "watch", path, ROOT / "lib"]
        declaration = """fn paint(dst: &mut [u64], n: usize) -> usize stack 0
    requires n <= dst.len()
    ensures result == n, forall i in 0..n: dst[i] == old(dst[i]) | 8,
        forall i in n..dst.len(): dst[i] == old(dst[i]);"""
        file = self.work / "paint.peli"
        with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as child:
            try:
                generation = application.Generation(child, self.work, {}, 0, 0, None, {})
                self.assertEqual(application.request(child, b"?")[0], b"units")
                self.assertTrue(generation.current())
                first = generation.proposal(declaration)
                self.assertTrue(first)
                path.write_text("fn main() -> error { return 1; }\n")
                changed = declaration.replace("| 8", "| 16")
                file.write_text(changed)
                expected = self.invoke(application.compiler(), "proposal", "--policy", file).stdout
                self.assertNotEqual(first, expected)
                self.assertEqual(generation.proposal(changed), expected)
                self.assertIsNone(generation.proposal("fn paint("))
                self.assertEqual(generation.proposal(declaration), first)
                self.assertFalse(generation.current())
                self.assertEqual(application.request(child, b"?")[0], b"units")
                self.assertTrue(generation.current())
            finally:
                child.stdin.close()
            self.assertEqual(child.wait(timeout=10), 0)

    def test_linked_requests_follow_loaded_bytes_and_module_selection(self):
        path = self.work / "main.pel"
        helper = self.work / "delta.pel"
        target = "macos" if sys.platform == "darwin" else "linux"
        shadow = self.work / f"delta.{target}.pel"
        initial = """use delta: local;
pub fn adjust(x: usize) -> usize {
    if x > 4 { return 4; }
    return x;
}
pub fn invert(x: usize) -> usize { return x ^ 1; }
fn main() -> error {
    if adjust(local()) != invert(2) { return 1; }
    return 0;
}
"""
        source = "fn local() -> usize { return 3; }\n"
        path.write_text(initial)
        helper.write_text(source)
        command = [PEL, "check", self.work, "adjust", "invert", "--exact-result"]
        with subprocess.Popen([*command, "--requests"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              cwd=self.work) as child:
            def receive(value):
                packet = value if isinstance(value, bytes) else json.dumps(value).encode()
                child.stdin.write(packet + b"\n")
                child.stdin.flush()
                self.assertTrue(select.select([child.stdout], [], [], 90)[0])
                return json.loads(child.stdout.readline())

            def ask(ticket, unchanged=False):
                response = receive({"id": ticket})
                self.assertEqual(response["id"], ticket)
                self.assertEqual(response["unchanged"], unchanged)
                self.assertEqual(response["program_status"], "open")
                self.assertEqual(response["inputs"][str(path)], identity(path)["sha256"])
                for name, expected in response["inputs"].items():
                    self.assertEqual(expected, identity(Path(name))["sha256"])
                a, b = response["components"]
                self.assertEqual((a["symbol"], b["symbol"]), ("adjust", "invert"))
                return a["component"], b["component"]

            try:
                for bad in ({"id": True}, b'{"id":1,"id":2}', b'{"id":3,"id":3}'):
                    refusal = receive(bad)
                    self.assertIn("error", refusal)
                    self.assertIsNone(refusal["id"])
                first, second = ask(0)
                self.assertTrue(first["accepted"] and second["accepted"])
                same, other = ask("same", True)
                for old, new in ((first, same), (second, other)):
                    self.assertEqual(old["receipt"], new["receipt"])
                    self.assertTrue(new["receipt_reused"])
                before = helper.stat()
                helper.write_text(source.replace("3", "2"))
                os.utime(helper, ns=(before.st_atime_ns, before.st_mtime_ns))
                caller, _ = ask(2)
                self.assertTrue(caller["proof_reused"])
                self.assertNotEqual(first["receipt"]["Linked"], caller["receipt"]["Linked"])
                shadow.write_text(source)
                for failed in ask(3) + ask(4, True):
                    self.assertFalse(failed["accepted"])
                    self.assertNotIn("receipt", failed)
                shadow.unlink()
                helper.write_text(source)
                path.write_text(initial.replace("return 4;", "return 5;"))
                changed, stable = ask(5)
                for field in ("Image", "Interface", "Linked"):
                    self.assertNotEqual(first["receipt"][field], changed["receipt"][field])
                self.assertEqual(stable["receipt"]["Image"], second["receipt"]["Image"])
                path.write_text(initial.replace("usize {\n", "usize ensures result == 1 {\n", 1))
                refused, good = ask(6)
                self.assertFalse(refused["accepted"])
                self.assertNotIn("receipt", refused)
                self.assertTrue(good["accepted"])
                path.write_text(initial)
                restored, _ = ask(7)
                self.assertEqual(restored["receipt"]["Linked"], first["receipt"]["Linked"])
                child.stdin.close()
                self.assertEqual(child.wait(timeout=30), 0)
            finally:
                if child.poll() is None:
                    child.terminate()
        for flag in ("--out", "--watch", "--types"):
            extra = [self.work / "proof"] if flag == "--out" else []
            self.invoke(*command, "--requests", flag, *extra, status=2)

    def test_byte_comparison_edits_replace_the_proof_and_the_interface(self):
        path = self.work / "main.pel"
        source = """pub fn within(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() { return false; }
    for i in 0..a.len() {
        if (a[i] ^ 128) < ((b[i] | 32) & 127) { return false; }
    }
    return true;
}
fn main() -> error {
    if within("az", "az") { return 0; }
    return 1;
}
"""
        path.write_text(source)
        command = [PEL, "check", self.work, "within", "--exact-result", "--json"]
        changed = source.replace("^ 128", "^ 129").replace(") < (", ") > (")
        wrong = changed.replace("-> bool {", "-> bool ensures result == false {")
        with self.watching(*command, timeout=90) as edit:
            first = json.loads(edit())
            second = json.loads(edit(path, changed))
            refused = json.loads(edit(path, wrong))
            restored = json.loads(edit(path, source))
        self.assertIn("(a[n - 1] ^ 128) >= ((b[n - 1] | 32) & 127)", first["declaration"])
        self.assertIn("(a[n - 1] ^ 129) <= ((b[n - 1] | 32) & 127)", second["declaration"])
        self.assertFalse(refused["component"]["accepted"])
        self.assertNotIn("receipt", refused["component"])
        for report in (first, second, restored):
            self.assertTrue(report["component"]["accepted"], report)
            self.assertEqual(report["program_status"], "open")
        for key in ("Image", "Interface", "Linked"):
            original = first["component"]["receipt"][key]
            self.assertNotEqual(second["component"]["receipt"][key], original)
            self.assertEqual(restored["component"]["receipt"][key], original)

    def test_first_match_watch_keeps_the_current_machine_claim(self):
        path = self.work / "main.pel"
        source = """pub fn cut(a: &[usize], key: usize) -> usize
    requires forall j in 1..a.len(): a[j - 1] <= a[j]
    ensures result <= a.len()
{
    for i in 0..a.len() {
        if a[i] > key { return i; }
    }
    return a.len();
}
fn main() -> error with alloc {
    let mut a = allocate[usize](56)?;
    if cut(a, 0) == 56 { return 0; }
    return 1;
}
"""
        path.write_text(source)
        command = [PEL, "check", self.work, "cut", "--exact-result", "--json"]
        alternate = source.replace("> key", ">= key")
        fresh = json.loads(self.invoke(*command).stdout)
        with self.watching(*command, timeout=90) as edit:
            first = json.loads(edit())
            changed = json.loads(edit(path, alternate))
            invalid = json.loads(edit(path, alternate.replace("result <= a.len()", "result == 0")))
            restored = json.loads(edit(path, source))
        self.assertFalse(invalid["component"]["accepted"])
        self.assertNotIn("receipt", invalid["component"])
        for report in (first, restored, changed):
            self.assertEqual(report["program_status"], "open")
            self.assertTrue(report["component"]["accepted"], report)
        self.assertIn("a[result] > key", first["declaration"])
        self.assertIn("a[result] >= key", changed["declaration"])
        for key in ("Image", "Interface", "Linked"):
            wanted = fresh["component"]["receipt"][key]
            self.assertEqual(first["component"]["receipt"][key], wanted)
            self.assertEqual(restored["component"]["receipt"][key], wanted)
            self.assertNotEqual(changed["component"]["receipt"][key], wanted)

    def test_result_projection_cannot_skip_an_unused_check(self):
        path = self.work / "main.pel"
        path.write_text("""pub fn keep(x: usize) -> usize {
    let ignored = x + 1;
    return x;
}
fn main() -> error {
    if keep(1) == 1 { return 0; }
    return 1;
}
""")
        program = self.work / "app"
        self.invoke(PEL, "build", self.work, "-o", program)
        self.invoke(program)
        command = [PEL, "check", self.work, "keep", "--exact-result", "--json"]
        report = json.loads(self.invoke(*command, status=1).stdout)
        self.assertIn("x + 1 <= 18446744073709551615", report["declaration"])
        self.assertFalse(report["component"]["accepted"])
        self.assertNotIn("receipt", report["component"])

    def test_wrapping_results_survive_word_reassociation(self):
        source = """pub fn slide(n: usize, a: usize, b: usize) -> usize {
    return n.wrapping_add(a).wrapping_add(b).wrapping_sub(a);
}

pub fn scale(x: usize, y: usize) -> usize {
    return x.wrapping_add(y).wrapping_mul(9).wrapping_sub(y.wrapping_mul(9)).wrapping_sub(x);
}

pub fn reflect(x: usize) -> usize {
    return x.wrapping_mul(18446744073709551615).wrapping_mul(18446744073709551615);
}

pub fn shifted(x: usize, y: usize, n: usize) -> usize {
    return x.mul_high(y).wrapping_add(n).wrapping_add(y).wrapping_sub(n);
}

fn main() -> error {
    if slide(18446744073709551615, 2, 3) != 2 { return 1; }
    if scale(18446744073709551615, 2) != 18446744073709551608 { return 2; }
    if reflect(9) != 9 { return 3; }
    if shifted(18446744073709551615, 9, 1) != 17 { return 4; }
    return 0;
}
"""
        (self.work / "main.pel").write_text(source)
        names = ("slide", "scale", "reflect", "shifted")
        bundle = self.work / "proof"
        command = [PEL, "check", self.work, *names, "--exact-result", "--out", bundle, "--python", "--json"]
        rows = json.loads(self.invoke(*command).stdout)["components"]
        for row, name in zip(rows, names, strict=True):
            self.assertEqual(row["symbol"], name)
            self.assertTrue(row["component"]["receipt"]["Python"])
            self.assertEqual(row["program_status"], "open")
            self.assertIn("wrapping_", row["declaration"])
        obj, program = bundle / "component.o", bundle / "program"
        program.chmod(0o700)
        self.invoke(program)
        parts = bundle / "symbols"
        for name, before, after in [
            ("slide", "wrapping_sub(a)", "wrapping_sub(b)"),
            ("scale", "y.wrapping_mul(9)", "y.wrapping_mul(10)"),
            ("shifted", "mul_high", "wrapping_mul"),
            ("shifted", "mul_high", "add_high"),
        ]:
            proof = parts / name
            wrong = self.work / "wrong.peli"
            page = (proof / "contract.peli").read_text()
            self.assertIn(before, page)
            wrong.write_text(page.replace(before, after))
            self.invoke(PEL, "check", wrong, "--code", obj, status=1)
            self.invoke(PEL, "verify", proof, wrong, "--object", obj, "--program", program, status=1)

    def test_unsupported_search_keeps_an_executable_body(self):
        path = self.work / "main.pel"
        program = self.work / "app"
        source = """pub fn choose(x: usize) -> usize
    ensures result == x % 17
{
    return x % 17;
}
fn main() -> error {
    if choose(40) == 6 { return 0; }
    return 1;
}
"""
        path.write_text(source)
        self.invoke(PEL, "build", self.work, "-o", program)
        self.invoke(program)
        path.write_text(source.replace("result == x % 17", "result == 6").replace("return x % 17;", "choose;"))
        self.invoke(PEL, "build", self.work, "-o", self.work / "bad", status=1)
        self.assertFalse((self.work / "bad").exists())

    def test_program_function_feedback(self):
        caller = self.work / "main.pel"
        module = self.work / "data.pel"
        start = """use data: at;
fn main() -> error {
    if at("abc", 1) == 98 { return 0; }
    return 1;
}
"""
        source = """pub fn at(table: &[u8], i: usize) -> usize
    requires i < table.len()
    ensures result == table[i]
{
    return table[i];
}
"""
        caller.write_text(start)
        module.write_text(source)
        command = [PEL, "check", self.work, "at", "--json"]
        with self.watching(*command, timeout=90) as edit:
            def check(*change, accepted=True, reused=False):
                report = json.loads(edit(*change))
                self.assertEqual(report["symbol"], "at")
                self.assertEqual(report["program_status"], "open")
                answer = report["component"]
                self.assertEqual(answer["accepted"], accepted, answer)
                if not accepted:
                    self.assertNotIn("receipt", answer)
                    return answer["reason"]
                receipt = answer["receipt"]
                self.assertEqual(answer["proof_reused"], reused)
                self.assertEqual(receipt["Symbol"], "at")
                self.assertEqual(receipt["Interface"], sha256(report["declaration"].encode()).hexdigest())
                self.assertEqual(receipt["Linked"], answer["program"]["sha256"])
                return receipt

            original = check()
            self.assertEqual(original["Linked"], check(module, source + "\n", reused=True)["Linked"])
            caller_only = check(caller, start.replace("98", "97"), reused=True)
            self.assertNotEqual(original["Linked"], caller_only["Linked"])
            self.assertEqual(original["Image"], caller_only["Image"])
            self.assertIn("trap", check(module, source.replace("requires i < table.len()", ""), accepted=False))
            self.assertIn("postcondition", check(module, source.replace("== table[i]", "== 0"), accepted=False))
            self.assertIn("postcondition", check(module, source.replace("return table[i]", "return 0"), accepted=False))
            self.assertIn("public function", check(module, source.replace("pub ", ""), accepted=False))
            self.assertEqual(check(module, source)["Interface"], original["Interface"])
        self.invoke(*command, "--types", status=2)
        self.invoke(*command, "--component", "data", status=2)
        self.invoke(PEL, "check", caller, "at", "at", status=2)

    def test_linked_coordinate_contracts(self):
        (self.work / "main.pel").write_text("""pub fn column(row: usize, pitch: usize, col: usize, step: usize) -> usize
    requires row < 4294967295, pitch <= 4294967295, col < pitch, step <= pitch
    ensures result == (row * pitch + col + step) % pitch
{
    let start = row * pitch;
    return (start + col + step) % pitch;
}

pub fn line(row: usize, pitch: usize, col: usize, step: usize) -> usize
    requires row < 4294967295, pitch <= 4294967295, col < pitch, step <= pitch
    ensures result == (row * pitch + col + step) / pitch
{
    return (row * pitch + (col + step)) / pitch;
}

pub fn unbounded(row: usize, pitch: usize, col: usize) -> usize
    requires col < pitch
    ensures result == (row * pitch + col) / pitch
{
    return (row * pitch + col) / pitch;
}

fn main() -> error {
    if column(26, 12, 4, 9) != 1 || line(26, 12, 4, 9) != 27 { return 1; }
    if unbounded(26, 12, 4) != 26 { return 2; }
    return 0;
}
""")
        exe = self.work / "grid"
        self.invoke(PEL, "build", self.work, "-o", exe)
        self.invoke(exe)
        names = ["column", "line", "unbounded"]
        report = json.loads(self.invoke(PEL, "check", self.work, *names, "--json", status=1).stdout)
        self.assertEqual(report["program_status"], "open")
        self.assertEqual([row["symbol"] for row in report["components"]], names)
        first, second, open_case = [row["component"] for row in report["components"]]
        for name, result in zip(names, (first, second)):
            self.assertTrue(result["accepted"], result)
            self.assertEqual(result["receipt"]["Symbol"], name)
            self.assertEqual(result["receipt"]["Linked"], result["program"]["sha256"])
        self.assertEqual(first["receipt"]["Linked"], second["receipt"]["Linked"])
        self.assertFalse(open_case["accepted"])
        self.assertNotIn("receipt", open_case)
        self.assertIn("trap", open_case["reason"])

    def test_watch_argument_program(self):
        module = self.work / "steps.pel"
        source = "pub fn step(x: usize) -> usize { return x + 1; }\n"
        module.write_text(source)
        entry = self.work / "application.pel"
        text = """use steps: step;

pub fn invoke(args: &[u8], buf: &mut [u8]) -> usize with io stack 4096
    requires buf.len() == 16
{
    return step(40);
}
"""
        entry.write_text(text)
        exe = self.work / "command"
        other = self.work / "again" / "command"
        other.parent.mkdir()

        for options in ([], ["--isolate", "step"]):
            command = [PEL, "build", entry, "invoke", *options]
            with self.watching(*command, "-o", exe, timeout=30) as edit:
                def check(status, value):
                    self.assertIn(b"machine obligations open", status)
                    self.invoke(exe, status=value)
                    self.invoke(*command, "-o", other)
                    self.assertEqual(exe.read_bytes(), other.read_bytes())

                check(edit(), 41)
                old = exe.read_bytes()
                self.assertIn(b"could not build", edit(module, source.replace("x + 1", "unknown")))
                self.assertEqual(exe.read_bytes(), old)
                self.assertIn(b"could not build", edit(module))
                self.assertEqual(exe.read_bytes(), old)
                check(edit(module, source.replace("1;", "2;")), 42)
                self.assertIn(b"could not build", edit(entry, text.replace("pub fn", "fn")))
                check(edit(entry, text.replace("step(40)", "step(37)")), 39)
                self.assertIn(b"could not build", edit(entry, text.replace("buf:", "buf")))
                check(edit(entry, text), 42)
                check(edit(module, source), 41)
                self.assertEqual(exe.read_bytes(), old)
        self.invoke(PEL, "build", entry, "invoke", "--watch", "-o", module, status=2)
        self.invoke(PEL, "build", entry, "invoke", "--watch", "--checks", "-o", exe, status=2)
        error = self.invoke(PEL, "build", entry, "invoke", "--watch", "--without", "missing", "-o", exe, status=2)
        self.assertIn(b"no fact is called", error.stderr)
        self.assertNotIn(b"Traceback", error.stderr)
        self.assertEqual(module.read_text(), source)

    def test_watch_named_program_proof(self):
        limit = self.work / "limits.pel"
        budget = "const LIMIT: usize = 100;\n"
        limit.write_text(budget)
        page = self.work / "step.pel"
        source = """use limits;

pub fn step(x: usize) -> usize
    requires x < LIMIT
    ensures result == x + 1
{
    return x + 1;
}
"""
        page.write_text(source)
        entry = self.work / "command.pel"
        text = """use step: step;

pub fn invoke(args: &[u8]) -> usize with io stack 4096
{
    return step(40);
}
"""
        exe = self.work / "command"
        proof = self.work / "proof"
        self.invoke(PEL, "check", page, "step", "--out", proof)

        def build(current, value):
            entry.write_text(current)
            self.invoke(PEL, "build", entry, "invoke", "--isolate", "step", "-o", exe)
            self.invoke(exe, status=value)
            return exe.read_bytes()

        second = build(text.replace("step(40)", "step(41)"), 42)
        first = build(text, 41)
        self.assertNotEqual(first, second)
        command = [PEL, "verify", proof, page, "step", "--program", exe, "--json"]

        def accepted(report, program):
            self.assertTrue(report["accepted"], report)
            receipt = report["receipt"]
            self.assertEqual(receipt["Symbol"], "step")
            self.assertEqual(receipt["Linked"], sha256(program).hexdigest())
            self.assertEqual(receipt["Linked"], report["program"]["sha256"])
            self.assertEqual(receipt["Image"], identity(proof / "body.bin")["sha256"])
            return receipt

        self.assertTrue(accepted(json.loads(self.invoke(*command, "--python").stdout), first)["Python"])
        with self.watching(*command, timeout=60) as edit:
            def refused(path, data):
                rejected = json.loads(edit(path, data))
                self.assertFalse(rejected["accepted"], rejected)
                self.assertNotIn("receipt", rejected)

            report = json.loads(edit())
            self.assertEqual(report["program_status"], "open")
            self.assertGreater(accepted(report, first)["Replayed"], 0)
            changed = json.loads(edit(exe, second))
            self.assertEqual(accepted(changed, second)["Replayed"], 0)
            bad = bytearray(second)
            bad[changed["program"]["at"]] ^= 1
            refused(exe, bad)
            self.assertEqual(accepted(json.loads(edit(exe, first)), first)["Replayed"], 0)
            refused(page, source.replace("== x + 1", "== x + 2"))
            accepted(json.loads(edit(page, source)), first)
            refused(limit, budget.replace("100", "200"))
            accepted(json.loads(edit(limit, budget)), first)
            refused(exe, None)
            (proof / "source.holproof").write_bytes(b"broken")
            accepted(json.loads(edit(exe, second)), second)
        self.invoke(*command, status=1)

    def test_program_function_group(self):
        main = self.work / "main.pel"
        start = """pub fn bump(x: usize) -> usize
    requires x < 100
    ensures result > x, result <= x + 2
{
    return x + 1;
}

pub fn down(x: usize) -> usize
    requires x > 0
    ensures result == x - 1
{
    return x - 1;
}

fn main() -> error {
    if down(bump(5)) < 5 { return 1; }
    return 0;
}
"""
        main.write_text(start)
        command = [PEL, "check", self.work, "bump", "down", "--json"]

        def results(raw, *, failed=False):
            group = json.loads(raw)
            self.assertEqual(group["scope"], "components")
            self.assertEqual(group["program_status"], "open")
            reports = group["components"]
            self.assertEqual([r["symbol"] for r in reports], ["bump", "down"])
            for i, report in enumerate(reports):
                self.assertEqual(report["program_status"], "open")
                result = report["component"]
                self.assertEqual(result["accepted"], i > 0 or not failed, result)
                if not result["accepted"]:
                    self.assertNotIn("receipt", result)
                    continue
                receipt = result["receipt"]
                self.assertEqual(receipt["Symbol"], report["symbol"])
                self.assertEqual(receipt["Interface"], sha256(report["declaration"].encode()).hexdigest())
                self.assertEqual(receipt["Linked"], result["program"]["sha256"])
            a, b = (r["component"] for r in reports)
            if not failed:
                self.assertEqual(a["receipt"]["Linked"], b["receipt"]["Linked"])
                self.assertEqual(a["object"]["sha256"], b["object"]["sha256"])
            return a, b

        revised = start.replace("return x + 1;", "return x + 2;")
        broken = start.replace("result > x", "result > x + 1")
        with self.watching(*command, timeout=90) as edit:
            first, other = results(edit())
            self.assertFalse(first["proof_reused"] or other["proof_reused"])
            changed, rest = results(edit(main, revised))
            self.assertFalse(changed["proof_reused"])
            self.assertTrue(rest["proof_reused"])
            self.assertTrue(rest["receipt"]["Retained"])
            self.assertFalse(rest.get("receipt_reused"))
            self.assertNotEqual(first["receipt"]["Image"], changed["receipt"]["Image"])
            self.assertEqual(other["receipt"]["Image"], rest["receipt"]["Image"])
            self.assertNotEqual(other["receipt"]["Linked"], rest["receipt"]["Linked"])
            lost, kept = results(edit(main, broken), failed=True)
            self.assertIn("postcondition", lost["reason"])
            self.assertTrue(kept["proof_reused"])
            hidden, kept = results(edit(main, start.replace("pub fn bump", "fn bump")), failed=True)
            self.assertIn("public function", hidden["reason"])
            self.assertTrue(kept["proof_reused"])
            fixed, rest = results(edit(main, start))
            self.assertFalse(fixed["proof_reused"])
            self.assertTrue(rest["proof_reused"])
            self.assertEqual(first["receipt"]["Image"], fixed["receipt"]["Image"])
            a, b = results(edit(main, start + "\n"))
            self.assertTrue(a["proof_reused"] and b["proof_reused"])
            self.assertTrue(a["receipt_reused"] and b["receipt_reused"])
        self.invoke(PEL, "check", self.work, "main", "down", status=2)
        target = self.work / "proofs"
        main.write_text(broken)
        results(self.invoke(*command, "--out", target, status=1).stdout, failed=True)
        self.assertFalse(target.exists())
        main.write_text(start)
        a, b = results(self.invoke(*command, "--out", target).stdout)
        obj, exe = target / "component.o", target / "program"
        for result in (a, b):
            receipt = result["receipt"]
            self.assertEqual(receipt["Linked"], sha256(exe.read_bytes()).hexdigest())
            self.assertEqual(result["object"]["sha256"], sha256(obj.read_bytes()).hexdigest())
            bundle = target / "symbols" / receipt["Symbol"]
            self.assertEqual(receipt["Interface"], sha256((bundle / "contract.peli").read_bytes()).hexdigest())
            self.assertEqual(receipt["Image"], sha256((bundle / "body.bin").read_bytes()).hexdigest())
        page = self.work / "expected.peli"
        page.write_text("fn down(x: usize) -> usize stack 0 requires x > 0 ensures result == x - 1;")
        options = [page, "--object", obj, "--program", exe, "--json"]
        selected = target / "symbols" / "down"
        received = json.loads(self.invoke(PEL, "verify", selected, *options).stdout)
        self.assertEqual(received["receipt"]["Image"], b["receipt"]["Image"])
        swapped = self.invoke(PEL, "verify", target / "symbols" / "bump", *options, status=1)
        self.assertFalse(json.loads(swapped.stdout)["accepted"])

    def test_watch_program_and_selected_dependencies(self):
        entry = self.work / "main.pel"
        rows = self.work / "rows.pel"
        shadow = self.work / "io.pel"
        original = "fn main() -> error { return 0; }\n"
        entry.write_text(original)
        program = """use rows: lend;
use io: write_all;
fn main() -> error with io {
    let a = allocate[u8](4)?;
    let mut b = allocate[u8](4)?;
    let view = lend(a, b);
    resize(b, 10)?;
    write_all(1, view)?;
    return 0;
}
"""
        lend = "fn lend(a:&[u8], b:&[u8]) -> &[u8] { return a[..]; }\n"
        self.assert_edits(self.work, [
            (None, None, 0),
            (entry, program, 1),
            (rows, lend, 0),
            (rows, lend.replace("a[..]", "a[1..]"), 0),
            (rows, lend.replace("a[..]", "b[1..]"), 1),
            (rows, lend, 0),
            (entry, program.replace("with io", "with alloc"), 1),
            (entry, program.replace("return 0;", "return true;"), 1),
            (entry, program[:-2], 1),
            (entry, program, 0),
            (shadow, "", 1),
            (shadow, None, 0),
            (rows, None, 1),
            (entry, original, 0),
        ])
        self.invoke(PEL, "check", "--types", "--watch", self.work, "--json", status=2)

    def test_watch_component_body_contract_and_override(self):
        packet = self.work / "packet"
        shutil.copytree(ROOT / "examples/packet", packet)
        entry = packet / "main.pel"
        body = packet / "load16.pel"
        policy = packet / "load16.peli"
        declaration = policy.read_text()
        implementation = body.read_text()
        invalid = implementation.replace("data[i: le u16]", "true")
        self.assert_edits(entry, [
            (None, None, 0),
            (body, invalid, 1),
            (body, implementation, 0),
            (policy, declaration.replace("fn load16(", "fn changed("), 1),
            (policy, None, 1),
            (policy, declaration, 0),
        ])
        body.write_text(invalid)
        code = self.work / "load16.o"
        code.write_bytes(b"unverified")
        self.assert_edits(entry, [
            (None, None, 0),
            (policy, declaration.replace("fn load16(", "fn changed("), 1),
            (policy, declaration, 0),
            (code, "different", 0),
        ], "--link", policy, code)

    def test_component_selection_and_override(self):
        packet = self.work / "packet"
        shutil.copytree(ROOT / "examples/packet", packet)
        parts = self.work / "objects"
        binary = self.work / "decode"
        report = self.work / "open.json"
        page = packet / "load16.peli"
        code = parts / "load16.o"
        self.invoke(PEL, "build", packet, "--objects", parts, "-o", binary, "--obligations", report)
        model = json.loads(report.read_bytes())
        self.assertEqual(model["functions"]["load16"], {
            "kind": "component", "module": "load16", "status": "open", "calls": [],
        })
        self.assertEqual(model["object"], identity(parts / "pel.program.o"))
        self.assertEqual(model["components"]["load16"], {"object": identity(code), "policy": identity(page)})
        self.assertEqual(model["inputs"]["load16.peli"], identity(page))
        for data in [b"", b"ab\xff", bytes(range(256)) * 255]:
            frame = len(data).to_bytes(2, "little") + data
            self.assertEqual(self.invoke(binary, data=frame).stdout, data)
            self.invoke(binary, data=frame[:-1], status=1)
        (packet / "load16.pel").write_text("impl load16 { return missing; }\n")
        self.invoke(PEL, "check", "--types", packet, status=1)
        supplied = self.invoke(PEL, "run", packet, "--link", page, code, data=b"\3\0abc")
        self.assertEqual(supplied.stdout, b"abc")
        self.invoke(PEL, "build", packet, "--link", page, code, "-o", page, status=2)
        self.assertEqual(identity(page), model["components"]["load16"]["policy"])
        page.write_text(page.read_text().replace("fn load16(", "fn other("))
        out = self.invoke(PEL, "check", "--types", packet, status=1)
        self.assertIn(b"expected a contract for impl 'load16'", out.stderr)

    def test_dependency_of_a_component(self):
        entry = self.work / "main.pel"
        entry.write_text("""use outer: transform;
fn main() -> error { if transform(3) == 11 { return 0; } return 1; }
""")
        for module, name, expression, spec in [
            ("inner", "double", "x + x", "x * 2"),
            ("outer", "transform", "double(x) + 5", "x * 2 + 5"),
        ]:
            (self.work / (module + ".peli")).write_text(
                f"fn {name}(x: usize) -> usize requires x < 100 ensures result == {spec};\n")
            deps = "use inner: double;\n" if module == "outer" else ""
            (self.work / (module + ".pel")).write_text(f"{deps}impl {name} {{ return {expression}; }}\n")
        report = self.work / "report"
        self.invoke(PEL, "build", entry, "--obligations", report, "--objects", "parts")
        self.invoke(self.work / "main")
        model = json.loads(report.read_bytes())
        self.assertEqual(model["functions"]["transform"]["calls"], ["double"])
        self.assertEqual(model["functions"]["double"]["module"], "inner")
        self.assertEqual(model["functions"]["transform"]["status"], "open")
        self.assertEqual(model["components"]["inner"]["object"], identity(self.work / "parts/inner.o"))
        self.assertEqual(model["components"]["outer"]["object"], identity(self.work / "parts/outer.o"))

    def test_parallel_work_tracks_both_loans_and_thread_obligations(self):
        path = self.work / "main.pel"
        path.write_text("""use tasks: Column, fill;
fn twice(x: usize) -> usize { return x + x; }
fn next(x: usize) -> usize { return x + 1; }

fn main() -> error with alloc {
    let mut a = Column { cells: allocate[usize](0)?, apply: fn twice };
    let mut b = Column { cells: allocate[usize](0)?, apply: fn next };
    parallel(fill(a), fill(b))?;
    if a.cells.len() != 4096 || b.cells.len() != 4096 { return 1; }
    for i in 0..4096 {
        if a.cells[i] != i + i || b.cells[i] != i + 1 { return 2; }
    }
    return 0;
}
""")
        tasks = self.work / "tasks.pel"
        source = """struct Column { cells: Buffer[usize], apply: fn(usize) -> usize }
fn fill(c: &mut Column) -> error with alloc {
    resize(c.cells, 4096)?;
    for i in 0..4096 { c.cells[i] = c.apply(i); }
    return 0;
}
"""
        tasks.write_text(source)
        report = self.work / "open.json"
        app = self.work / "columns"
        for opts in ((), ("--without-search",)):
            self.invoke(PEL, "build", path, *opts, "-o", app, "--obligations", report)
            self.invoke(app)
            ledger = json.loads(report.read_text())
            self.assertEqual(ledger["status"], "open")
            self.assertIn("thread_lifetimes", ledger["open"])
            self.assertIn("memory_visibility", ledger["open"])
            join, = [f for f in ledger["functions"].values() if "parallel" in f]
            self.assertEqual(join["status"], "open")
            self.assertEqual(join["parallel"], join["calls"])
            self.assertEqual(len(join["parallel"]), 2)
            app.unlink()
            report.unlink()
        initial = path.read_text()
        sequential = initial.replace("parallel(fill(a), fill(b))?", "fill(a)?; fill(b)?")
        with self.watching(PEL, "build", path, "-o", app) as edit:
            self.assertIn(b"wrote ", edit())
            self.invoke(app)
            self.assertIn(b"wrote ", edit(tasks, source.replace("apply(i)", "apply(i + 1)")))
            self.invoke(app, status=1)
            self.assert_fresh(app, path)
            self.assertIn(b"wrote ", edit(tasks, source))
            self.assertIn(b"wrote ", edit(path, sequential))
            self.invoke(app)
            self.assert_fresh(app, path)
            self.assertIn(b"conflicting", edit(path, initial.replace("fill(b)", "fill(a)")))
            self.assertIn(b"wrote ", edit(path, initial))
            self.invoke(app)
            self.assert_fresh(app, path)

    def test_parallel_io_keeps_effects_and_joins_before_cleanup(self):
        path = self.work / "main.pel"
        text = """use file: File, create_file, write_file;

fn write_to(out: &mut File, data: &[u8]) -> error with io {
    write_file(out, data)?;
    return 0;
}

fn main() -> error with io {
    using first = create_file("first")?;
    using second = create_file("second")?;
    parallel(write_to(first, "abc"), write_to(second, "xyz"))?;
    return 0;
}
"""
        path.write_text(text)
        report, app = self.work / "open.json", self.work / "files"
        for opts in ((), ("--without-search",)):
            self.invoke(PEL, "build", path, *opts, "-o", app, "--obligations", report)
            ledger = json.loads(report.read_text())
            group, = [f for f in ledger["functions"].values() if f.get("parallel_io")]
            self.assertEqual(group["parallel"], group["calls"])
            self.assertEqual(group["status"], "open")
            for name in ("concurrent_io", "host_thread_safety", "thread_scheduling"):
                self.assertIn(name, ledger["open"])
            self.invoke(app)
            for name, data in (("first", b"abc"), ("second", b"xyz")):
                self.assertEqual((self.work / name).read_bytes(), data)
                (self.work / name).unlink()
            app.unlink()
            report.unlink()

        path.write_text(text.replace("write_to(second,", "write_to(first,"))
        error = self.invoke(PEL, "build", path, "-o", app, status=1)
        self.assertIn(b"overlapping loans", error.stderr)

    def test_parallel_operands_complete_once_before_either_call(self):
        path = self.work / "main.pel"
        source = """struct Seen { count: usize }

fn next(counter: &mut Seen, stop: usize) -> (usize, error) {
    counter.count = counter.count + 1;
    if counter.count == stop { return (0, 41); }
    return (counter.count, 0);
}

fn put(target: &mut [usize], value: usize) -> error {
    target[0] = value;
    return 0;
}

fn assign(data: &mut [usize], c: &mut Seen, stop: usize) -> error with alloc {
    return parallel(
        put(data[..1], next(c, stop)?),
        put(data[1..], next(c, stop)?)
    );
}

fn main() -> error with alloc {
    let mut data = allocate[usize](2)?;
    for stop in 1..3 {
        let mut c = Seen { count: 0 };
        match try assign(data, c, stop) {
            ok { return 1; }
            error(n) { if n != 41 || c.count != stop { return 2; } }
        }
        if data[0] != 0 || data[1] != 0 { return 3; }
    }
    let mut c = Seen { count: 0 };
    assign(data, c, 0)?;
    if c.count != 2 || data[0] != 1 || data[1] != 2 { return 4; }
    return 0;
}
"""
        path.write_text(source)
        app = self.work / "jobs"
        for opts in ((), ("--without-search",)):
            self.invoke(PEL, "build", path, *opts, "-o", app)
            self.invoke(app)
        wider = source.replace("value: usize", "value: usize, extra: usize").replace(
            " = value;", " = value + extra;").replace("next(c, stop)?)", "next(c, stop)?, 0)")
        changed = wider.replace("put(data[1..], next(c, stop)?, 0)", "put(data[1..], next(c, stop)?, 1)")
        with self.watching(PEL, "build", path, "-o", app) as edit:
            self.assertIn(b"wrote ", edit())
            for text, status in [(wider, 0), (changed, 1), (source, 0)]:
                self.assertIn(b"wrote ", edit(path, text))
                self.invoke(app, status=status)
                self.assert_fresh(app, path)
            self.assertIn(b"conflicting", edit(path, source.replace("data[1..]", "data[..1]")))
            self.assertIn(b"wrote ", edit(path, wider))
            self.invoke(app)
            self.assert_fresh(app, path)

    def test_parallel_sort_preserves_input_order_across_the_split(self):
        path = self.work / "main.pel"
        path.write_text("""use ordering: stable_sort, parallel_stable_sort;

struct Job { weight: usize, arrival: usize }

fn first(rank: &[usize], a: Job, b: Job) -> bool {
    return rank[a.weight] < rank[b.weight];
}

fn check(n: usize) -> error with alloc {
    let mut rank = allocate[usize](17)?;
    for i in 0..17 { rank[i] = (i * 11 + 3) % 5; }
    let mut a = allocate[Job](n)?;
    let mut b = allocate[Job](n)?;
    for i in 0..n {
        let job = Job { weight: (i * 3 + i * i) % 17, arrival: i };
        a[i] = job;
        b[i] = job;
    }
    parallel_stable_sort[Job, usize, fn first](rank, a)?;
    stable_sort[Job, usize, fn first](rank, b)?;
    for i in 0..n {
        if a[i].weight != b[i].weight || a[i].arrival != b[i].arrival { return 1; }
        if i > 0 {
            let l = rank[a[i-1].weight];
            let r = rank[a[i].weight];
            if l > r || (l == r && a[i-1].arrival >= a[i].arrival) { return 2; }
        }
    }
    return 0;
}

fn main() -> error with alloc {
    for i in 0..131 { check(i)?; }
    return check(65537);
}
""")
        app = self.work / "jobs"
        for opts in ((), ("--without-search",)):
            self.invoke(PEL, "build", path, *opts, "-o", app)
            self.invoke(app)

    def test_native_linking(self):
        disabled = self.work / "disabled"
        disabled.mkdir()
        names = ["cc", "c++", "gcc", "g++", "clang", "clang++", "llc", "opt", "llvm-as", "llvm-config"]
        for name in names:
            (disabled / name).symlink_to(shutil.which("false"))
        env = dict(os.environ, PATH=str(disabled) + os.pathsep + os.environ["PATH"])
        compiler = application.compiler()
        command = self.invoke(compiler, "linker", env=env).stdout.split(b"\0")
        self.assertEqual(command[0], b"ld")
        self.assertEqual(command.count(b""), 1)
        split = command.index(b"")
        if sys.platform == "darwin":
            self.assertIn(b"-lSystem", command[split + 1:])
        else:
            self.assertIn(b"-l:Scrt1.o", command[:split])
            self.assertIn(b"-lc", command[split + 1:])
            self.assertEqual(command[-1], b"-l:crtn.o")
        tools = ROOT / "compiler/programs"
        out = self.work / "two words"
        self.invoke(compiler, "exe", "--entry", "reverse", tools / "array.pel",
                    tools / "reverse.pel", "-o", out, env=env)
        data = b"one\0\ntwo\n"
        self.assertEqual(self.invoke(out, data=data, env=env).stdout, b"two\none\0\n")
        sample = self.work / "data file"
        sample.write_bytes(data)
        copied = self.invoke(PEL, "run", ROOT / "examples/cat", "--", sample, env=env)
        self.assertEqual(copied.stdout, data)

    def test_program_object_and_size_diff(self):
        tool = self.work / "size_diff"
        parts = self.work / "parts"
        report = self.work / "open.json"
        self.invoke(PEL, "build", ROOT / "examples/size_diff", "-o", tool,
                    "--objects", parts, "--obligations", report)
        program = parts / "pel.program.o"
        manifest = json.loads(report.read_bytes())
        self.assertEqual(manifest["status"], "open")
        self.assertEqual(manifest["object"], identity(program))
        self.assertEqual(manifest["components"], {})
        self.assertGreater(len(objects.rows(program)), 1)

        source = ROOT / "examples/packet/load16.pel"
        page = source.with_suffix(".peli")
        mac = self.work / "apple.o"
        linux = self.work / "linux.o"
        for target, output in (("macos", mac), ("linux", linux)):
            self.invoke(PEL, "build", source, "--contract", page, "--library",
                        "--system", target, "-o", output)

        def sizes(path):
            result = {}
            for _, _, name, lo, hi, _ in objects.rows(path):
                result[name] = result.get(name, 0) + hi - lo
            return result

        for a, b in ((program, program), (mac, linux), (program, linux), (mac, program)):
            before, after = sizes(a), sizes(b)
            expected = {k: (before.get(k, 0), after.get(k, 0)) for k in before.keys() | after.keys()}
            header, *lines = self.invoke(tool, a, b).stdout.decode().splitlines()
            self.assertEqual(header, "before\tafter\tname")
            seen, changes = {}, []
            for line in lines:
                x, y, name = line.split("\t")
                self.assertNotIn(name, seen)
                seen[name] = (int(x), int(y))
                changes.append(abs(int(x) - int(y)))
            self.assertEqual(seen, expected)
            self.assertEqual(changes, sorted(changes, reverse=True))

        bad = self.work / "short.o"
        for path in (mac, linux):
            data = path.read_bytes()
            for prefix in (b"", data[:3], data[:24], data[:len(data) // 2]):
                bad.write_bytes(prefix)
                self.assertEqual(self.invoke(tool, program, bad, status=1).stdout, b"")
        self.assertEqual(self.invoke(tool, program, status=1).stdout, b"")

    def test_size_diff_preserves_first_seen_order_after_growth(self):
        def object_file(name, rows):
            strings = bytearray(b"\0")
            symbols = bytearray(24)
            for label, size, section in rows:
                symbols += struct.pack("<IBBHQQ", len(strings), 18, 0, section, 0, size)
                strings += label.encode() + b"\0"
            code = bytes(65536 + 8)
            start = 64 + len(code)
            names = start + len(symbols)
            headers = (names + len(strings) + 7) & ~7
            data = bytearray(struct.pack("<16sHHIQQQIHHHHHH", objects.ELF, 1, 183, 1,
                                         0, 0, headers, 0, 64, 0, 0, 64, 5, 0))
            data += code + symbols + strings
            data += bytes(headers - len(data) + 64)
            for kind, flags, at, length, link, width in [
                (1, 6, 64, 65536, 0, 0),
                (1, 6, 64 + 65536, 8, 0, 0),
                (2, 0, start, len(symbols), 4, 24),
                (3, 0, names, len(strings), 0, 0),
            ]:
                data += struct.pack("<IIQQQQIIQQ", 0, kind, flags, 0, at, length, link, 1, 1, width)
            path = self.work / name
            path.write_bytes(data)
            return path

        before = object_file("before.o", [
            ("lima", 3, 2), ("uniform", 4, 2), ("xray", 256, 1), ("left", 0, 1), ("unchanged", 5, 2),
            ("late", 65536, 1), ("delta", 9, 1), ("alpha", 1, 2), ("papa", 255, 1), ("lima", 5, 1),
        ])
        after = object_file("after.o", [
            ("left", 8, 2), ("uniform", 12, 1), ("new", 1, 1), ("unchanged", 5, 2), ("xray", 0, 1),
            ("lima", 0, 1), ("new", 7, 2), ("added", 65536, 1), ("zero", 0, 1), ("papa", 511, 1),
        ])
        expected = (b"before\tafter\tname\n65536\t0\tlate\n0\t65536\tadded\n"
                    b"256\t0\txray\n255\t511\tpapa\n9\t0\tdelta\n8\t0\tlima\n"
                    b"4\t12\tuniform\n0\t8\tleft\n0\t8\tnew\n1\t0\talpha\n"
                    b"5\t5\tunchanged\n0\t0\tzero\n")
        bad_name = object_file("bad.o", [("left", 1, 1), ("bad\tname", 8, 2)])
        bad_size = object_file("extent.o", [("left", 1, 1), ("small", 8, 2), ("large", 9, 2)])
        tool = self.work / "size_diff"
        for options in [(), ("--without-search",)]:
            self.invoke(PEL, "build", ROOT / "examples/size_diff", "-o", tool, *options)
            self.assertEqual(self.invoke(tool, before, after).stdout, expected)
            for invalid in [bad_name, bad_size]:
                self.assertEqual(self.invoke(tool, before, invalid, status=1).stdout, b"")

    def test_project_commands_load_only_the_build_driver(self):
        entry = """
import sys
sys.path.insert(0, sys.argv.pop(1))
import cli

try:
    cli.command_line()
finally:
    loaded = {"pel", "verify", "component", "goals"} & sys.modules.keys()
    if loaded:
        raise AssertionError(loaded)
"""
        command = [sys.executable, "-ISB", "-c", entry, ROOT / "core"]
        output = self.work / "two words"
        self.invoke(*command, "build", EXAMPLE, "--without-search", "-o", output)
        data = b"one\ntwo\n"
        self.assertEqual(self.invoke(output, data=data).stdout, b"two\none\n")
        self.assertEqual(self.invoke(*command, "run", EXAMPLE, data=data).stdout, b"two\none\n")
        error = self.invoke(*command, "build", EXAMPLE, "--library", status=2)
        self.assertIn(b"--library is unavailable for a program with fn main()", error.stderr)

    def test_run_binary_stream(self):
        result = self.invoke(PEL, "run", EXAMPLE, data=b"first\n\n\xff\x00\r\nlast")
        self.assertEqual(result.stdout, b"last\n\xff\x00\r\n\nfirst")

    def test_checked_sources_and_open_machine_obligations(self):
        entry = EXAMPLE / "main.pel"
        self.invoke(PEL, "check", "--types", entry)
        check = json.loads(self.invoke(PEL, "check", "--json", EXAMPLE, status=1).stdout)
        self.assertEqual(check["types"], "checked")
        self.assertEqual(check["status"], "open")
        self.assertIs(check["proved"], False)
        self.assertEqual(check["entry"], "main")
        functions = check["functions"]
        self.assertTrue(all(unit["status"] == "open" and unit["kind"] == "body" for unit in functions.values()))
        vector = "pel_local.local6_vector_"
        self.assertEqual(functions["pel_local.main"]["calls"], [
            "pel_local.read_all", "pel_local.reverse_lines", vector + "items.8", "pel_local.write_all",
        ])
        self.assertCountEqual(functions["pel_local.reverse_lines"]["calls"], [
            vector + "vector.8", vector + "reserve.8", vector + "append.8", vector + "append.8",
        ])
        self.assertEqual(functions[vector + "append.8"]["calls"], [vector + "reserve.8"])

        binary = self.work / "reverse_lines"
        report = self.work / "open.json"
        self.invoke(PEL, "build", entry, "-o", binary, "--obligations", report)
        model = json.loads(report.read_bytes())
        self.assertEqual(model["format"], "pel-program-obligations-v1")
        self.assertEqual(model["status"], "open")
        self.assertEqual(model["entry"], "main")
        self.assertNotIn("direct_branches", functions["block_end"])
        linked = functions | {"block_end": {**functions["block_end"], "direct_branches": 3}}
        self.assertEqual(model["functions"], linked)
        self.assertEqual(model["components"], {})
        self.assertEqual(model["executable"], identity(binary))
        modules = [entry, EXAMPLE / "lines.pel", ROOT / "lib/io.pel", ROOT / "lib/vector.pel"]
        self.assertEqual(model["inputs"], {path.name: identity(path) for path in modules})

        long_line = b"\x80" * 65537
        for data, expected in [
            (b"", b""),
            (b"\n", b"\n"),
            (b"abc", b"abc"),
            (b"\na", b"a\n"),
            (b"ab\n\n", b"\nab\n"),
            (b"x\ny", b"y\nx"),
            (b"x\ny\n", b"y\nx\n"),
            (b"\nfoo\n\nbar\n", b"bar\n\nfoo\n\n"),
            (b"a\n" + long_line, long_line + b"\na"),
        ]:
            with self.subTest(size=len(data)):
                self.assertEqual(self.invoke(binary, data=data).stdout, expected)

    def test_loan_error_points_to_imported_source(self):
        (self.work / "main.pel").write_text("""use rows: print_row;

fn main() -> error with io {
    print_row()?;
    return 0;
}
""")
        rows = self.work / "rows.pel"
        rows.write_text("""use io: write_all;
use vector: vector, items, reserve;

fn print_row() -> error with io {
    let mut row = vector[u8]()?;
    let view = items(row);
    reserve(row, 42)?;
    write_all(1, view)?;
    return 0;
}
""")
        result = self.invoke(PEL, "check", "--types", self.work, status=1)
        self.assertIn(f"{rows}:7:", result.stderr.decode())
        self.assertIn(b"live view", result.stderr)


if __name__ == "__main__":
    unittest.main()
