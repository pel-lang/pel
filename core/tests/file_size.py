import errno
import json
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
BLOCK = 65536
PROGRAM = r"""use file: open_file, append_file, read_file, write_file, contents, file_size;
use process: argument;
use io: read_all, read_limit, read_all_with_hint, write_all;
use digits: parse_uint, format_uint;

fn equal(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() { return false; }
    for i in 0..a.len() {
        if a[i] != b[i] { return false; }
    }
    return true;
}

fn number(fd: usize, value: usize) -> error with io {
    let mut out = local_array[u8](20);
    let n = format_uint(out, value, 10)?;
    write_all(fd, out[..n])?;
    return 0;
}

fn run() -> error with io {
    let mode = argument(0)?;
    let path = argument(1)?;
    let text = argument(2)?;
    let count = parse_uint(text, 10)?;
    if equal(mode, "hint") {
        let data = read_all_with_hint(0, count)?;
        write_all(1, data)?;
        return 0;
    }
    if equal(mode, "limit") {
        match try read_limit(0, count) {
            ok(data) { write_all(1, data)?; return 0; }
            error(code) {
                let tail = read_all(0)?;
                write_all(1, tail)?;
                return code;
            }
        }
    }
    using file = open_file(path)?;
    if equal(mode, "size") {
        number(1, file_size(file)?)?;
        return 0;
    }
    if equal(mode, "stream") {
        match try file_size(file) {
            ok(size) { return 1001; }
            error(code) { if code != 22 { return code; } }
        }
        let bytes = contents(file)?;
        write_all(1, bytes)?;
        return 0;
    }
    let size = file_size(file)?;
    let mut scratch = local_array[u8](1024);
    let mut left = count;
    while left > 0 {
        let mut take = left;
        if take > scratch.len() { take = scratch.len(); }
        let n = read_file(file, scratch[..take])?;
        if n == 0 { break; }
        left = left - n;
    }
    if file_size(file)? != size { return 1002; }
    let data = contents(file)?;
    write_all(1, data)?;
    let empty = contents(file)?;
    if empty.len() != 0 { return 1003; }
    if equal(mode, "append") {
        {
            using dest = append_file(path)?;
            write_file(dest, "tail")?;
        }
        if file_size(file)? != size + 4 { return 1004; }
        let tail = contents(file)?;
        write_all(1, tail)?;
    }
    return 0;
}

fn main() -> error with io {
    match try run() {
        ok { return 0; }
        error(code) { number(2, code)?; return code; }
    }
}
"""


class FileSize(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(folder.cleanup)
        cls.work = Path(folder.name)
        (cls.work / "main.pel").write_text(PROGRAM)
        cls.tools = []
        for name, options in (("default", []), ("ordinary", ["--without-search"])):
            exe = cls.work / name
            report = exe.with_suffix(".json")
            subprocess.run([ROOT / "bin/pel", "build", cls.work, *options, "-o", exe,
                            "--obligations", report], check=True, cwd=cls.work, timeout=60)
            cls.tools.append(exe)

    def invoke(self, mode, path="-", count=0, data=b"", expected=b"", error=0, **options):
        for exe in self.tools:
            with self.subTest(build=exe.name, mode=mode, count=count, size=len(data)):
                result = subprocess.run([exe, mode, path, str(count)], input=data, capture_output=True,
                                        cwd=self.work, timeout=20, **options)
                self.assertEqual(result.returncode, int(error != 0), result.stderr)
                self.assertEqual(result.stderr, str(error).encode() if error else b"")
                self.assertEqual(len(result.stdout), len(expected))
                self.assertEqual(result.stdout, expected)

    def test_native_declarations(self):
        for exe in self.tools:
            calls = json.loads(exe.with_suffix(".json").read_bytes())["functions"]
            for name in ("fstat", "lseek"):
                self.assertEqual(calls[name]["abi"], "posix")
                self.assertEqual(calls[name]["status"], "open")
            self.assertEqual(calls["fstat"]["pointer_args"], [1])

    def test_size_and_current_offset(self):
        path = self.work / "binary file"
        for size in (0, 1, BLOCK - 1, BLOCK, BLOCK + 1, 3 * BLOCK + 113):
            data = (bytes(range(256)) * (size // 256 + 1))[:size]
            path.write_bytes(data)
            self.invoke("size", path, expected=str(size).encode())
            for skip in sorted({0, 7, size // 2, size}):
                self.invoke("contents", path, skip, expected=data[skip:])

    def test_sparse_size(self):
        path = self.work / "sparse"
        size = (1 << 32) + 17
        with path.open("wb") as file:
            file.truncate(size)
        self.invoke("size", path, expected=str(size).encode())
        with path.open("wb") as file:
            file.seek(2 * BLOCK)
            file.write(b"x")
        self.invoke("contents", path, BLOCK, expected=bytes(BLOCK) + b"x")

    def test_growth_after_eof(self):
        path = self.work / "changing"
        for exe in self.tools:
            path.write_bytes(b"first")
            result = subprocess.run([exe, "append", path, "2"], capture_output=True, timeout=10)
            self.assertEqual((result.returncode, result.stdout, result.stderr), (0, b"rsttail", b""))

    def test_nonregular_files(self):
        data = bytes(range(256)) * 777
        self.invoke("stream", "/dev/stdin", data=data, expected=data)
        self.invoke("stream", "/dev/null")
        self.invoke("size", self.work, error=errno.EINVAL)
        self.invoke("stream", self.work, error=errno.EISDIR)

    def test_stale_size_hints(self):
        data = bytes(range(256)) * 803
        for hint in (0, 1, BLOCK - 1, BLOCK, BLOCK + 1, len(data), len(data) + 1, (1 << 64) - 1):
            self.invoke("hint", count=hint, data=data, expected=data)
        self.invoke("hint", count=BLOCK)

    def test_limit_still_consumes_one_excess_byte(self):
        for limit in (0, 1, BLOCK, BLOCK + 1):
            data = bytes(limit)
            self.invoke("limit", count=limit, data=data, expected=data)
            self.invoke("limit", count=limit, data=data + b"!rest", expected=b"rest", error=errno.EFBIG)
        self.invoke("limit", count=(1 << 64) - 1, data=b"ok", expected=b"ok")

    @unittest.skipUnless(sys.platform == "linux", "Linux address-space limit")
    def test_exact_hint_and_failed_preallocation(self):
        def cap():
            resource.setrlimit(resource.RLIMIT_AS, (32 << 20, 32 << 20))

        path = self.work / "dense"
        data = bytes(range(256)) * (20 << 12)
        path.write_bytes(data)
        self.invoke("contents", path, expected=data, preexec_fn=cap)
        self.invoke("hint", count=(64 << 20), data=b"small", expected=b"small", preexec_fn=cap)


if __name__ == "__main__":
    unittest.main()
