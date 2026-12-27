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
        self.assertEqual(model["functions"]["pel_host_os_sync"]["kind"], "host")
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

    def test_wrong_platform_signature(self):
        for declaration, call in [
            ("os_arg_count(index: usize) -> usize", "let n = os_arg_count(0);"),
            ("os_argument(i: usize, out: &[u8]) -> (usize, error)", 'let n = os_argument(0, "")?;'),
            ("os_open(path: &[u8], mode: usize) -> usize", 'let n = os_open("", 1);'),
            ("os_close(fd: usize) -> usize", "let n = os_close(1);"),
            ("os_sync() -> error", "os_sync()?;"),
        ]:
            self.entry.write_text(f"""extern fn {declaration} with io;
fn main() -> error with io {{ {call} return 0; }}""")
            failed = self.invoke(PEL, "check", "--types", self.entry, status=1)
            self.assertIn(b"incompatible platform declaration", failed.stderr)

    def test_platform_symbol_overlap(self):
        self.entry.write_text("""use file: open_file;
pub fn open(x: usize) -> usize { return x; }
fn main() -> error with io {
    using file = open_file("data")?;
    return open(0);
}
""")
        failed = self.invoke(PEL, "build", self.entry, "-o", self.exe, status=1)
        self.assertIn(b"conflicts with a platform call", failed.stderr)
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
