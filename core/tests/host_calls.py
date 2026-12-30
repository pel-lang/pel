from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"

STORE = """use process: argument_count, argument;
use file: create_file, append_file, contents, open_file, write_file, sync_file;
use io: read_all, write_all;

fn main() -> error with io {
    if argument_count() != 2 { return 22; }
    let name = argument(0)?;
    let mode = argument(1)?;
    if mode.len() == 0 {
        using reader = open_file(name)?;
        let saved = contents(reader)?;
        write_all(1, saved)?;
        return 0;
    }
    let data = read_all(0)?;
    if mode[0] == 43 {
        using stream = append_file(name)?;
        write_file(stream, data)?;
        sync_file(stream)?;
    } else {
        using stream = create_file(name)?;
        write_file(stream, data)?;
        sync_file(stream)?;
    }
    return 0;
}
"""
POSITIONAL = """use file: open_file, create_file, append_file, read_at, read_exact_at, write_at,
    write_all_at, read_file, write_file, set_length, sync_file;
use io: MAX_BYTES, NO_PROGRESS, TOO_LARGE, read_all, write_all;
use process: argument;

fn store(path: &[u8], bytes: &[u8]) -> error with io {
    using f = create_file(path)?;
    write_file(f, "x")?;
    write_all_at(f, 2, bytes)?;
    let end = bytes.len() + 2;
    if write_at(f, end, "ignored")? != 7 { return 31; }
    write_file(f, "y")?;
    if write_at(f, end, "")? != 0 { return 32; }
    set_length(f, end)?;
    match try write_all_at(f, MAX_BYTES - 1, "bad") {
        ok { return 33; }
        error(code) { if code != TOO_LARGE { return 34; } }
    }
    match try set_length(f, MAX_BYTES + 1) {
        ok { return 35; }
        error(code) { if code != TOO_LARGE { return 36; } }
    }
    sync_file(f)?;
    return 0;
}

fn load(path: &[u8], size: usize) -> error with io {
    using f = open_file(path)?;
    let mut data = allocate[u8](size)?;
    read_exact_at(f, 2, data)?;
    let mut tail = allocate[u8](2)?;
    if read_at(f, size + 1, tail)? != 1 { return 41; }
    if read_at(f, 4294967296, tail)? != 0 { return 42; }
    match try read_exact_at(f, size + 1, tail) {
        ok { return 43; }
        error(code) { if code != NO_PROGRESS { return 44; } }
    }
    match try read_at(f, MAX_BYTES, tail) {
        ok(n) { return 45; }
        error(code) { if code != TOO_LARGE { return 46; } }
    }
    if read_file(f, tail)? != 2 { return 47; }
    write_all(1, tail)?;
    write_all(1, data)?;
    return 0;
}

fn main() -> error with io {
    let path = argument(0)?;
    let bytes = read_all(0)?;
    store(path, bytes)?;
    load(path, bytes.len())?;
    using f = append_file(path)?;
    match try write_all_at(f, 0, "bad") {
        ok { return 51; }
        error(code) { if code != 22 { return 52; } }
    }
    match try set_length(f, 1) {
        ok { return 53; }
        error(code) { if code != 22 { return 54; } }
    }
    return 0;
}
"""
NATIVE = """unsafe extern "C" fn getpid() -> u32 with io;
unsafe extern "posix" fn pread(fd: u32, out: &mut [u8], offset: usize) -> (usize, error) with io;

fn main() -> error with io {
    if getpid() == 0 { return 1; }
    let mut data = allocate[u8](8)?;
    match try pread(2147483647, data, 0) {
        ok(n) { return 2; }
        error(code) { if code != 9 { return 3; } }
    }
    return 0;
}
"""
SCOPES = """use io: write_all;
use process: argument_count;

seal {
    affine struct Guard { id: usize, status: usize }
    private fn finish(g: &mut Guard) -> error with io {
        if g.id == 1 { write_all(1, "A")?; }
        if g.id == 2 { write_all(1, "B")?; }
        if g.id == 3 { write_all(1, "C")?; }
        return g.status;
    }
    fn guard(id: usize, status: usize) -> (Guard, error) with io finally finish {
        return (Guard { id: id, status: status }, 0);
    }
}

fn run(mode: usize) -> error with io {
    using outer = guard(1, 0)?;
    {
        let mut code = 0;
        if mode >= 3 { code = 7; }
        using inner = guard(2, code)?;
        if mode == 1 { return 0; }
        if mode == 2 || mode == 4 { fail 11; }
    }
    write_all(1, ".")?;
    let mut i = 0;
    while true {
        {
            using inner = guard(3, 0)?;
            i = i + 1;
            if i == 1 { continue; }
            break;
        }
    }
    write_all(1, "!")?;
    return 0;
}

fn main() -> error with io {
    let mode = argument_count();
    match try run(mode) {
        ok { if mode <= 1 { return 0; } }
        error(code) {
            if mode == 3 && code == 7 { return 0; }
            if (mode == 2 || mode == 4) && code == 11 { return 0; }
        }
    }
    return 1;
}
"""
TASK = """seal {
    affine struct Task { id: usize }
    private extern fn record(id: usize, data: &[u8]) -> error with io;
    private extern fn receive(out: &mut [u8]) -> (usize, error) with io;
    private fn finish(t: &mut Task) -> error with io {
        record(t.id, "done")?;
        return 0;
    }
    fn acquire(id: usize) -> (Task, error) with io finally finish {
        record(id, "begin")?;
        return (Task { id: id }, 0);
    }
    fn transfer() -> error with io {
        let mut buf = allocate[u8](3)?;
        if receive(buf)? != 3 { return 1; }
        record(0, buf)?;
        return 0;
    }
}
fn work() -> error with io {
    using one = acquire(1)?;
    using two = acquire(2)?;
    transfer()?;
    return 0;
}
fn main() -> error with io {
    match try work() {
        ok { return 0; }
        error(code) {
            if code == 15 { return 0; }
            return code;
        }
    }
}
"""
ADAPTER = """#include "pel_host.h"
#include <stdio.h>
#include <string.h>

uint64_t pel_host_record(uint64_t id, const uint8_t *data, uint64_t n) {
    putchar('0' + id);
    if (n) fwrite(data, 1, n, stdout);
    if (n == 4 && !memcmp(data, "done", 4)) return 13 + id;
    return 0;
}

pel_result pel_host_receive(uint8_t *out, uint64_t n) {
    size_t k = fread(out, 1, n, stdin);
    if (k != n) return (pel_result){0, 12};
    return (pel_result){k, 0};
}
"""


class HostCalls(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.entry = self.root / "main.pel"
        self.source = self.root / "task.c"
        self.exe = self.root / "program"
        self.report = self.root / "open.json"

    def invoke(self, *command, data=b"", status=0):
        result = subprocess.run(command, input=data, cwd=self.root, capture_output=True, timeout=30)
        self.assertEqual(result.returncode, status, (command, result.stderr[-500:]))
        return result

    def test_read_multiple_files(self):
        program = ROOT / "examples/cat"
        raw = bytes(range(256)) * 989
        inputs = {"one name": b"\0first\n", "blank": b"", "-last": raw}
        for name, data in inputs.items():
            (self.root / name).write_bytes(data)
        result = self.invoke(PEL, "run", program, "--", *inputs)
        self.assertEqual(result.stdout, b"".join(inputs.values()))
        self.invoke(PEL, "build", program, "-o", self.exe)
        self.assertIn(b"usage:", self.invoke(self.exe, status=1).stderr)
        result = self.invoke(self.exe, "one name", "missing", "-last", status=1)
        self.assertEqual(result.stdout, inputs["one name"])
        self.assertEqual(self.invoke(self.exe, *(["blank"] * 1024), "-last").stdout, raw)

    def test_create_append_sync_and_reopen(self):
        self.entry.write_text(STORE)
        parts = self.root / "parts"
        self.invoke(PEL, "build", self.entry, "-o", self.exe, "--obligations", self.report, "--objects", parts)
        model = json.loads(self.report.read_bytes())
        self.assertEqual(model["status"], "open")
        self.assertEqual(model["host"]["pel.platform.o"]["sha256"],
                         sha256((parts / "pel.platform.o").read_bytes()).hexdigest())
        self.assertEqual(model["functions"]["open"], {"status": "open", "kind": "host", "abi": "posix",
                                                      "calls": [], "pointer_args": [0], "variadic_from": 2})
        for name in ("fsync", "close"):
            self.assertEqual(model["functions"][name], {"status": "open", "kind": "host",
                                                        "abi": "posix", "calls": []})
        self.assertTrue({"pread", "pwrite", "ftruncate"}.isdisjoint(model["functions"]))
        name = "saved records"
        self.invoke(self.exe, name, "", status=1)
        self.invoke(self.exe, name, "new", data=b"ab\xff")
        self.invoke(self.exe, name, "new", data=b"oops", status=1)
        self.invoke(self.exe, name, "+", data=b"\0c")
        self.assertEqual(self.invoke(self.exe, name, "").stdout, b"ab\xff\0c")
        self.assertEqual((self.root / name).read_bytes(), b"ab\xff\0c")
        self.entry.write_text(STORE.replace("argument(0)?", '"short\\0suffix"'))
        self.invoke(PEL, "run", self.entry, "--", "ignored", "new", status=1)
        self.assertFalse((self.root / "short").exists())

    def test_nested_finalizers(self):
        self.entry.write_text(SCOPES)
        self.invoke(PEL, "build", self.entry, "-o", self.exe)
        for count, expected in enumerate([b"B.CC!A", b"BA", b"BA", b"BA", b"BA"]):
            self.assertEqual(self.invoke(self.exe, *(["arg"] * count)).stdout, expected)

    def test_native_interfaces(self):
        self.entry.write_text(NATIVE)
        self.invoke(PEL, "build", self.entry, "-o", self.exe, "--obligations", self.report)
        model = json.loads(self.report.read_bytes())
        self.assertEqual(model["status"], "open")
        for name, abi in (("getpid", "C"), ("pread", "posix")):
            self.assertEqual(model["functions"][name],
                             {"status": "open", "kind": "host", "calls": [], "abi": abi})
        self.invoke(self.exe)

    def test_positioned_io(self):
        self.entry.write_text(POSITIONAL)
        self.invoke(PEL, "build", self.entry, "-o", self.exe, "--obligations", self.report)
        model = json.loads(self.report.read_bytes())
        for name in ("pread", "pwrite", "ftruncate"):
            self.assertEqual(model["functions"][name],
                             {"status": "open", "kind": "host", "calls": [], "abi": "posix"})
        for name, data in (("empty", b""), ("short", b"\xff"), ("multi", bytes(range(256)) * 900)):
            self.assertEqual(self.invoke(self.exe, name, data=data).stdout, b"xy" + data)
            self.assertEqual((self.root / name).read_bytes(), b"xy" + data)

    def test_publish_new(self):
        self.entry.write_text(r"""use file: File, write_file, publish_new;
fn save(out:&mut File, data:&[u8]) -> error with io {
    write_file(out, data)?;
    if data.len() == 1 { return 42; }
    return 0;
}
fn attempt(path:&[u8], data:&[u8]) -> usize with io {
    match try publish_new[u8, fn save](path, data) {
        ok { return 0; }
        error(code) { return code; }
    }
}
fn main() -> error with io {
    if attempt("", "ok") != 22 { return 1; }
    if attempt("box/", "ok") != 22 { return 2; }
    if attempt("box/file\0extra", "ok") != 22 { return 3; }
    if attempt("box/file", "x") != 42 { return 4; }
    publish_new[u8, fn save]("box/file", "done\0")?;
    if attempt("box/file", "other") == 0 { return 5; }
    return 0;
}
""")
        folder = self.root / "box"
        folder.mkdir()
        self.invoke(PEL, "build", self.entry, "-o", self.exe, "--obligations", self.report)
        self.invoke(self.exe)
        self.assertEqual(list(folder.iterdir()), [folder / "file"])
        self.assertEqual((folder / "file").read_bytes(), b"done\0")
        calls = json.loads(self.report.read_text())["functions"]
        for name, args in (("mkstemp", [0]), ("link", [0, 1]), ("unlink", [0])):
            self.assertEqual(calls[name], {"kind": "host", "abi": "posix", "status": "open",
                                           "pointer_args": args, "calls": []})

    def test_wrong_platform_signature(self):
        for declaration, call in [
            ("os_arg_count(index: usize) -> usize", "let n = os_arg_count(0);"),
            ("os_argument(i: usize, out: &[u8]) -> (usize, error)", 'let n = os_argument(0, "")?;'),
        ]:
            self.entry.write_text(f"""extern fn {declaration} with io;
fn main() -> error with io {{ {call} return 0; }}""")
            failed = self.invoke(PEL, "check", "--types", self.entry, status=1)
            self.assertIn(b"incompatible platform declaration", failed.stderr)

    def test_shared_native_symbol(self):
        self.entry.write_text("""use file: open_file;
seal {
    private unsafe extern "posix" fn dup(fd: u32) -> (u32, error) with io;
    private unsafe extern "posix" fn release(copy: u32) -> error with io = "close";

    fn copy_stdout() -> error with io {
        let copy = dup(1)?;
        release(copy)?;
        return 0;
    }
}

fn main() -> error with io {
    using file = open_file("main.pel")?;
    copy_stdout()?;
    return 0;
}
""")
        self.invoke(PEL, "build", self.entry, "-o", self.exe, "--obligations", self.report)
        functions = json.loads(self.report.read_bytes())["functions"]
        self.assertEqual(functions["close"],
                         {"status": "open", "kind": "host", "calls": [], "abi": "posix"})
        callers = {name for name, row in functions.items() if "close" in row["calls"]}
        self.assertIn("pel_local.close_file", callers)
        self.assertIn("pel_local.copy_stdout", callers)
        self.invoke(self.exe)

    def test_platform_symbol_overlap(self):
        self.entry.write_text("""use file: open_file;
pub fn open(x: usize) -> usize { return x; }
fn main() -> error with io {
    using file = open_file("data")?;
    return open(0);
}
""")
        failed = self.invoke(PEL, "build", self.entry, "-o", self.exe, status=1)
        self.assertIn(b"conflicting linked symbol 'open'", failed.stderr)
        source = self.entry.read_text().replace("pub fn open(", "fn open(")
        self.entry.write_text(source)
        self.invoke(PEL, "build", self.entry, "-o", self.exe)
        (self.root / "data").write_bytes(b"")
        self.invoke(self.exe)

    def test_host_calls_and_cleanup_status(self):
        self.entry.write_text(TASK)
        self.source.write_text(ADAPTER)
        self.invoke(PEL, "check", "--types", self.entry)
        self.invoke(PEL, "build", self.entry, "--host", self.source, "-o", self.exe,
                    "--obligations", self.report)
        model = json.loads(self.report.read_bytes())
        self.assertEqual(model["host"]["host1.c"]["sha256"], sha256(self.source.read_bytes()).hexdigest())
        self.assertEqual(model["functions"]["pel_host_receive"],
                         {"status": "open", "calls": [], "kind": "host"})
        self.assertEqual(self.invoke(self.exe, data=b"xyz").stdout, b"1begin2begin0xyz2done1done")
        self.assertEqual(self.invoke(self.exe, data=b"a", status=1).stdout, b"1begin2begin2done1done")
        self.invoke(PEL, "build", self.entry, "--host", self.source, "-o", self.source, status=2)
        self.assertEqual(self.source.read_text(), ADAPTER)
        self.source.write_text(ADAPTER.replace("pel_result pel_host_receive", "uint64_t pel_host_receive"))
        failed = self.invoke(PEL, "run", self.entry, "--host", self.source, status=1)
        self.assertIn(b"conflicting types", failed.stderr)


if __name__ == "__main__":
    unittest.main()
