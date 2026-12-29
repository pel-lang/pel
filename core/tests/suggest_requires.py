import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from argparse import Namespace
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from unittest.mock import patch


PEL = Path(__file__).resolve().parents[2] / "bin/pel"


class Suggestions(unittest.TestCase):
    def define(self, file, *args, success=True):
        done = subprocess.run([PEL, "define", file, *args], capture_output=True, timeout=30)
        self.assertEqual(done.returncode == 0, success, (done.stdout, done.stderr))
        return (done.stdout if success else done.stderr).decode()

    def test_module_edits_reselect_exactly(self):
        with tempfile.TemporaryDirectory() as folder:
            entry = Path(folder) / "client.pel"
            dep = Path(folder) / "part.pel"
            dep.write_bytes(b"fn get(data: &[u8], i: usize) -> usize\r\n"
                            b"    requires i < 32\r\n"
                            b"{ return data[i]; }\r\n")
            entry.write_text("use part;\n"
                             "pub fn run(d: &[u8], j: usize) -> usize {\n"
                             "    if j == 42 { return 0; }\n"
                             "    return get(d, j);\n"
                             "}\n")
            before = {p: p.read_bytes() for p in (entry, dep)}
            old = self.define(entry, "run")
            description = self.define(entry, "run", "--suggest-requires")
            self.assertIn("No files changed", description)
            info = json.loads(self.define(entry, "run", "--suggest-requires", "--json"))
            self.assertIs(info["advisory"], True)
            self.assertIs(info["ordinary"]["same"], True)
            self.assertEqual(info["ordinary"]["original_sha256"], info["ordinary"]["revised_sha256"])
            self.assertIn("defined, value", info["example"])
            self.assertEqual({Path(e["file"]) for e in info["edits"]}, set(before))
            self.assertEqual({p: p.read_bytes() for p in before}, before)
            self.assertEqual(self.define(entry, "run"), old)
            self.assertIn("undefined", self.define(entry, "run", "--example", "d=[]", "j=0"))
            for edit in info["edits"]:
                path = Path(edit["file"])
                self.assertEqual(edit["sha256"], hashlib.sha256(before[path]).hexdigest())
                data = path.read_bytes()
                at = edit["byte_offset"]
                self.assertEqual(data[:at].count(b"\n") + 1, edit["line"])
                path.write_bytes(data[:at] + edit["insert"].encode() + data[at:])
            self.assertNotEqual(self.define(entry, "run"), old)
            self.assertIn("outside requires", self.define(entry, "run", "--example", "d=[]", "j=0"))
            self.assertIn("defined, value 0", self.define(entry, "run", "--example", "d=[]", "j=42"))
            self.assertIn("tried", self.define(entry, "run", "--sample", "4"))
            self.assertIn("path_result", self.define(entry, "run", "--executable"))

    def test_unavailable_bytes_leave_comparison_unknown(self):
        with patch.object(sys, "path", [str(PEL.parents[1] / "core"), *sys.path]):
            import definitions
        with tempfile.TemporaryDirectory() as folder:
            file = Path(folder) / "demo.pel"
            file.write_text("fn f(i: usize) -> usize { return i + 1; }")
            files = definitions.sources(file)
            compiler = definitions.InstalledCompiler(PEL.parents[1] / "target/release/pel-core", Path(folder))
            render = compiler.render

            def unavailable(outputs, action, source, *rest):
                if action == "compile" and b"requires" in source:
                    raise definitions.Rejected("ordinary build failed")
                return render(outputs, action, source, *rest)

            out = StringIO()
            args = Namespace(file=file, function=[], json=True)
            with patch.object(compiler, "render", unavailable), redirect_stdout(out):
                definitions.suggestions(compiler, args, files, files.source)
            info = json.loads(out.getvalue())
            self.assertIs(info["ordinary"]["same"], None)
            self.assertIsNone(info["ordinary"]["revised_sha256"])
            self.assertEqual(info["ordinary"]["errors"], {"revised": "ordinary build failed"})
            self.assertTrue(info["edits"])

    def test_single_file_order_and_refusals(self):
        with tempfile.TemporaryDirectory() as folder:
            file = Path(folder) / "demo.pel"
            file.write_text("fn load(a: &[u8]) -> usize { return a[1]; }\n"
                            "fn grab(a: &[u8]) -> usize { return load(a); }\n")
            info = json.loads(self.define(file, "grab", "--suggest-requires", "--json"))
            self.assertEqual([e["function"] for e in info["edits"]], ["grab", "load"])
            first, last = info["edits"]
            self.assertGreater(first["byte_offset"], last["byte_offset"])
            self.define(file, "grab", "--suggest-requires", "--sample", "5", success=False)
            self.define(file, "grab", "--json", success=False)
            file.write_text("fn f(n: usize) -> usize requires n == 0 { return 1 / n; }")
            self.assertIn("defined example", self.define(file, "f", "--suggest-requires", success=False))


if __name__ == "__main__":
    unittest.main()
