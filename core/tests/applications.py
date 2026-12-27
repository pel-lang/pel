from hashlib import sha256
import json
import os
import select
import signal
import shutil
from pathlib import Path
import subprocess
import tempfile
import unittest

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

    def invoke(self, *args, data=b"", status=0):
        result = subprocess.run(args, input=data, capture_output=True, cwd=self.work, timeout=60)
        self.assertEqual(result.returncode, status, (args, result.stderr[-700:]))
        return result

    def assert_edits(self, path, edits, *options):
        command = [PEL, "check", "--types", path, *options]
        with subprocess.Popen([*command, "--watch"], cwd=self.work, start_new_session=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as child:
            try:
                for source, text, status in edits:
                    if source:
                        if text is None:
                            source.unlink()
                        else:
                            staged = source.with_suffix(".saving")
                            staged.write_text(text)
                            staged.replace(source)
                    report = b""
                    while b"waiting for a change" not in report:
                        self.assertTrue(select.select([child.stdout], [], [], 10)[0], (source, text, report))
                        data = os.read(child.stdout.fileno(), 65536)
                        self.assertTrue(data, report)
                        report += data
                    actual = report.split(b" changed\n")[-1].split(b"waiting for a change")[0]
                    fresh = self.invoke(*command, status=status)
                    self.assertEqual(actual, fresh.stdout + fresh.stderr, (source, text))
            finally:
                if child.poll() is None:
                    child.send_signal(signal.SIGINT)
                try:
                    child.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    child.kill()
                    raise
            self.assertEqual(child.returncode, 0)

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
        self.assertEqual(functions["pel_local.main"]["calls"], [
            "pel_local.read_all", "pel_local.reverse_lines", "pel_local.items.8", "pel_local.write_all",
        ])
        self.assertCountEqual(functions["pel_local.reverse_lines"]["calls"], [
            "pel_local.vector.8", "pel_local.reserve.8", "pel_local.append.8", "pel_local.append.8",
        ])
        self.assertEqual(functions["pel_local.append.8"]["calls"], ["pel_local.reserve.8"])

        binary = self.work / "reverse_lines"
        report = self.work / "open.json"
        self.invoke(PEL, "build", entry, "-o", binary, "--obligations", report)
        model = json.loads(report.read_bytes())
        self.assertEqual(model["format"], "pel-program-obligations-v1")
        self.assertEqual(model["status"], "open")
        self.assertEqual(model["entry"], "main")
        self.assertEqual(model["functions"], functions)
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
