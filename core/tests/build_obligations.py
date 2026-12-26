from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import obligations
import program
import verify

CORE = Path(__file__).resolve().parents[1]
PEL = CORE.parent / "bin/pel"
TOOL = CORE.parent / "target/release/pel-core"
SYSTEM = verify.SYSTEM
SOURCE = """use middle;
pub fn demo(args: &[u8], room: &mut [u8]) -> usize with io
    requires room.len() >= 16
{
    room[0] = 3;
    if valid(b"NEVER_PRINT_THIS") && valid(args) {
        return delegated(room[0]);
    }
    return 5;
}
"""
MIDDLE = """use base;
fn delegated(x: usize) -> usize { return plus(x); }
fn valid(s: &[u8]) -> bool { return length[u8](s) > 0; }
"""
BASE = """fn unused(x: usize) -> usize { return x + 4; }
inline fn plus(x: usize) -> usize
    requires x < 255
    ensures result > x
{ return x + 1; }
fn length[T](s: &[T]) -> usize { return s.len(); }
"""


def fingerprint(path):
    raw = path.read_bytes()
    return {"bytes": len(raw), "sha256": sha256(raw).hexdigest()}


class BuildObligations(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.cache = self.work / "cache"
        env = patch.dict(os.environ, PEL_CACHE=str(self.cache), PEL_CACHE_SIZE="1")
        env.start()
        self.addCleanup(env.stop)
        self.file = self.work / "private-name.pel"
        self.base = self.work / "base.pel"
        self.middle = self.work / "middle.pel"
        self.file.write_text(SOURCE)
        self.base.write_text(BASE)
        self.middle.write_text(MIDDLE)

    def cli(self, *args, fails=False):
        cmd = [PEL, "build", self.file, "demo", *args]
        run = subprocess.run(cmd, cwd=self.work, capture_output=True, text=True)
        self.assertEqual(run.returncode != 0, fails, run.stderr)
        self.assertNotIn("Traceback", run.stderr)
        return run.stderr if fails else run.stdout

    def build(self, folder, *flags, expected=4):
        path = self.work / folder
        path.mkdir()
        report, binary = path / "open.json", path / "demo"
        log = self.cli("--out", binary, "--obligations", report, "--room", "room=128", *flags)
        self.assertNotIn("accepted", log)
        self.assertEqual(report.stat().st_mode & 0o777, 0o600)
        raw = report.read_text()
        for hidden in (str(self.work), self.file.name, "NEVER_PRINT_THIS", "pub fn", "unused"):
            self.assertNotIn(hidden, raw)
        model = json.loads(raw)
        self.assertEqual(model["status"], "open")
        self.assertEqual(model["entry"], "demo")
        self.assertEqual(model["executable"], fingerprint(binary))
        self.assertEqual(model["target"], {"architecture": "aarch64", "system": SYSTEM})
        self.assertEqual(model["room_bytes"], {"room": 128})
        self.assertEqual(subprocess.run([binary]).returncode, expected)
        self.assertTrue(all(f["status"] == "open" for f in model["functions"].values()))
        return model

    def test_selection_and_payload(self):
        model = self.build("first")
        self.assertEqual(model["format"], "pel-build-obligations-v1")
        paths = {".": self.file, "middle": self.middle, "base": self.base}
        self.assertEqual(model["inputs"], {name: fingerprint(p) for name, p in paths.items()})
        self.assertEqual(model["compiler_sha256"], fingerprint(TOOL)["sha256"])
        chosen, body = self.work / "chosen.pel", self.work / "body.bin"
        subprocess.run([TOOL, "select", self.file, "demo", self.work, self.middle, self.base], check=True)
        subprocess.run([TOOL, "compile", chosen, self.work, "--system", SYSTEM], check=True)
        self.assertEqual(model["selection"], fingerprint(chosen))
        binary = (self.work / "first/demo").read_bytes()
        self.assertEqual(binary.count(body.read_bytes()), 1)
        self.assertEqual(model["payload"], fingerprint(body) | {"offset": binary.index(body.read_bytes())})
        functions = model["functions"]
        calls = {
            "demo": ["delegated", "valid"],
            "valid": ["length_u8"],
            "delegated": ["plus"],
            "length_u8": [],
            "plus": [],
        }
        self.assertEqual({f: row["calls"] for f, row in functions.items()}, calls)
        for name, row in functions.items():
            self.assertEqual(row["callers"], sorted(n for n, deps in calls.items() if name in deps))
        self.assertEqual(functions["demo"]["origin"], {"module": ".", "line": 2})
        self.assertEqual(functions["valid"]["origin"], {"module": "middle", "line": 3})
        self.assertEqual(functions["length_u8"]["origin"], {"module": "base", "line": 6})
        self.assertEqual(functions["plus"]["kind"], "inline")
        self.assertIsNone(functions["plus"]["frame"])
        self.assertTrue(all(not row["proof_blockers"] for row in functions.values()))
        self.assertEqual(functions["plus"]["conditions"], {"requires": 1, "ensures": 1, "releases": 0})
        self.assertTrue(functions["demo"]["with_io"])
        self.assertFalse(functions["valid"]["with_io"])
        self.assertIn("no check of it", self.cli("--out", self.work / "demo", "--room", "room=128"))
        self.assertEqual((self.work / "demo").read_bytes(), binary)
        tools = verify.toolchain(verify.tool_hashes(TOOL, TOOL.parent), TOOL.parent, os.environ)
        verify.decide(self.cache, chosen.read_bytes(), tools, model["payload"]["sha256"], "")
        self.assertIn("accepted", self.cli("--out", self.work / "demo", "--room", "room=128"))
        self.assertEqual(self.build("cached"), model)

    def test_edit_import(self):
        first = self.build("before")
        self.base.write_text(BASE.replace("x + 4", "x + 8"))
        idle = self.build("idle")
        self.assertNotEqual(first["inputs"]["base"], idle["inputs"]["base"])
        self.assertEqual(first["selection"], idle["selection"])
        self.assertEqual(first["executable"], idle["executable"])
        self.base.write_text(BASE.replace("x + 1", "x + 2"))
        active = self.build("active", expected=5)
        for field in ("inputs", "selection", "payload", "executable"):
            self.assertNotEqual(active[field], first[field])

    def test_runtime_checks(self):
        for flag, mode in (("--checks", "checked"), ("--checks-needed", "needed")):
            model = self.build(mode, flag)
            self.assertEqual(model["runtime_checks"], mode)
            self.cli("--out", self.work / "demo", "--room", "room=128", flag)
            self.assertEqual(fingerprint(self.work / "demo"), model["executable"])

    def test_default_output(self):
        self.file.write_text("pub fn demo(args: &[u8]) -> usize with io { return 0; }")
        self.cli()
        binary = self.work / "demo"
        expected = binary.read_bytes()
        binary.unlink()
        self.cli("--obligations", "new.json")
        self.assertEqual(binary.read_bytes(), expected)
        self.assertEqual(json.loads((self.work / "new.json").read_text())["executable"], fingerprint(binary))
        self.cli("--obligations", "next.json", fails=True)
        self.assertFalse((self.work / "next.json").exists())
        self.assertEqual(binary.read_bytes(), expected)

    def test_system_and_pages(self):
        self.file.write_text("""use system;
fn show(src: &[u8; 1], args: &[u8]) -> error with io {
    let mut backup: [u64; 7];
    let mut data: [u8] = pages(8192)?;
    backup[6] = src[0];
    data[0] = backup[6];
    let (_, e) = write(OUTPUT, data[..1]);
    return e;
}
pub fn demo(args: &[u8]) -> usize with io stack 65536 {
    if show(b"A", args) != 0 { return 1; }
    return 0;
}
""")
        self.cli("--obligations", "report.json")
        self.assertEqual(subprocess.check_output([self.work / "demo"]), b"A")
        model = json.loads((self.work / "report.json").read_text())
        units = model["functions"]
        self.assertEqual(units["show"]["pages"], [4])
        self.assertEqual(units["show"]["proof_blockers"], ["pages"])
        self.assertEqual(units["show"]["frame"], {
            "input_words": 3, "local_array_words": 2, "page_wrapper_words": 7, "proof_limit_words": 12,
        })
        self.assertEqual(units["demo"]["proof_blockers"], [])
        self.assertEqual(units["write"]["callers"], ["show"])
        self.assertEqual(units["write"]["kind"], "system")
        self.assertEqual(units["write"]["origin"]["module"], "system")
        self.assertEqual(model["inputs"]["system"], fingerprint(CORE / "system" / f"{SYSTEM}.pel"))
        chosen = self.work / "chosen.pel"
        files = verify.used_files(self.file, SYSTEM)
        subprocess.run([TOOL, "select", self.file, "demo", self.work, *files], check=True)
        other = "macos" if SYSTEM == "linux" else "linux"
        wrong = subprocess.run([TOOL, "units", chosen, "--system", other], capture_output=True)
        self.assertNotEqual(wrong.returncode, 0)
        self.assertEqual(wrong.stdout, b"")
        self.assertIn(b"pages needs one target system", wrong.stderr)

    def test_frame_limits(self):
        functions, calls = [], []
        cases = [(20, 0, False), (21, 0, True), (10, 1, False), (11, 1, True), (9, 2, True)]
        for n, arrays, _ in cases:
            params = ", ".join(f"x{k}: usize" for k in range(n))
            args = ", ".join(str(k) for k in range(n))
            body = " ".join(f"let mut a{k}: [u64; 16];" for k in range(arrays))
            functions.append(f"fn take{n}({params}) -> usize {{ {body} return x{n-1}; }}")
            calls.append(f"if take{n}({args}) != {n-1} {{ return {n}; }}")
        entry = "pub fn demo(args: &[u8]) -> usize with io stack 4096 {"
        self.file.write_text("\n".join([*functions, entry, *calls, "return 0; }"]))
        self.cli("--obligations", "open.json")
        subprocess.run([self.work / "demo"], check=True)
        units = json.loads((self.work / "open.json").read_text())["functions"]
        for n, arrays, blocked in cases:
            row = units[f"take{n}"]
            self.assertEqual(row["frame"], {
                "input_words": n, "local_array_words": 2 * arrays, "page_wrapper_words": 0,
                "proof_limit_words": 12 if arrays else 20,
            })
            self.assertEqual(row["proof_blockers"], ["extended_call_frame"] if blocked else [])
            self.assertEqual(row["status"], "open")

    def test_two_blockers_and_an_inlined_call(self):
        params = ", ".join(f"x{k}: usize" for k in range(21))
        args = ", ".join(str(k) for k in range(21))
        self.file.write_text(f"""inline fn folded({params}) -> usize {{ return x0; }}
fn mapped({params}) -> error with io {{
    let mut empty: [u8] = pages(0)?;
    return folded({args});
}}
pub fn demo(args: &[u8]) -> usize with io stack 4096 {{ return mapped({args}); }}
""")
        self.cli("--checks", "--obligations", "open.json")
        subprocess.run([self.work / "demo"], check=True)
        units = json.loads((self.work / "open.json").read_text())["functions"]
        self.assertEqual(units["mapped"]["proof_blockers"], ["pages", "extended_call_frame"])
        self.assertEqual(units["mapped"]["frame"]["page_wrapper_words"], 25)
        self.assertEqual(units["folded"]["callers"], ["mapped"])
        self.assertEqual(units["folded"]["proof_blockers"], [])
        self.assertIsNone(units["folded"]["frame"])

    def test_refusals(self):
        path = self.work / "open"
        out = self.work / "demo"
        for flags in (("--library",), ("--fastest", "missing"), ("--room", "wrong=128")):
            self.cli("--obligations", path, *flags, fails=True)
        self.cli("--obligations", out, fails=True)
        self.cli("--obligations", self.file, fails=True)
        self.cli("--obligations", "missing/report", fails=True)
        self.assertEqual(self.file.read_text(), SOURCE)
        self.base.write_text("//= 42 .\n" + BASE)
        self.assertIn("origins", self.cli("--obligations", path, fails=True))
        self.base.write_text(BASE.replace("x + 1", "unknown"))
        self.cli("--obligations", path, fails=True)
        self.assertFalse(out.exists() or path.exists())
        self.base.write_text(BASE)
        path.symlink_to("missing")
        self.cli("--obligations", path, fails=True)
        self.assertTrue(path.is_symlink())
        self.assertFalse(out.exists() or (self.work / "missing").exists())
        self.file.write_text("use files;\n" + SOURCE)
        self.assertIn("shadow", self.cli("--obligations", "files.pel", fails=True))
        self.assertFalse(out.exists() or (self.work / "files.pel").exists())

    def test_missing_payload(self):
        report, out = self.work / "open", self.work / "demo"
        with self.assertRaisesRegex(ValueError, "payload"):
            with obligations.stage(TOOL, self.file, "demo", SYSTEM, out, report) as (build, binary):
                program.build(self.file, "demo", SYSTEM, binary, {"room": 128}, report=build)
                binary.write_bytes(b"damaged")
        self.assertFalse(out.exists() or report.exists())

    def test_publication_conflict(self):
        report, out = self.work / "open", self.work / "demo"
        for conflict in (report, out, self.base):
            with self.assertRaises((FileExistsError, ValueError)):
                with obligations.stage(TOOL, self.file, "demo", SYSTEM, out, report) as (build, binary):
                    program.build(self.file, "demo", SYSTEM, binary, {"room": 128}, report=build)
                    conflict.write_text("keep")
            self.assertEqual(conflict.read_text(), "keep")
            conflict.unlink()
            self.assertFalse(out.exists() or report.exists())


if __name__ == "__main__":
    unittest.main()
