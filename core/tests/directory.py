import errno
import os
from pathlib import Path
import resource
import struct
import subprocess
import tempfile
import unittest


PEL = Path(__file__).resolve().parents[2] / "bin/pel"
PROGRAM = r"""use directories: Directory, open_directory, read_directory;
use file: open_file, contents;
use io: read_all, write_all;
use process: argument_count, argument;

fn list(dir: &mut Directory) -> error with io {
    while true {
        let name = read_directory(dir)?;
        if name.len() == 0 { break; }
        write_all(1, name)?;
        write_all(1, "\0")?;
    }
    let last = read_directory(dir)?;
    if last.len() != 0 { fail 1001; }
    return 0;
}

fn stop(path: &[u8], early_error: bool) -> error with io {
    using dir = open_directory(path)?;
    let first = read_directory(dir)?;
    if first.len() == 0 { fail 1002; }
    if early_error { fail 1003; }
    return 0;
}

fn run() -> error with io {
    let path = read_all(0)?;
    using dir = open_directory(path)?;
    if argument_count() == 0 { return list(dir); }
    let name = read_directory(dir)?;
    let other = argument(0)?;
    for i in 0..64 {
        stop(other, false)?;
        match try stop(other, true) {
            ok { fail 1004; }
            error(code) { if code != 1003 { fail code; } }
        }
    }
    using input = open_file(name)?;
    let data = contents(input)?;
    write_all(1, data)?;
    return 0;
}

fn main() -> error with io {
    match try run() {
        ok { return 0; }
        error(code) {
            let mut status = local_array[u8](8);
            status[0: le u64] = code;
            write_all(2, status)?;
            return code;
        }
    }
}
"""


def limit_files():
    resource.setrlimit(resource.RLIMIT_NOFILE, (24, 24))


class Directory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(folder.cleanup)
        cls.root = Path(folder.name)
        (cls.root / "main.pel").write_text(PROGRAM)
        cls.tools = []
        for name, flags in (("default", []), ("ordinary", ["--without-search"])):
            tool = cls.root / name
            subprocess.run([PEL, "build", cls.root, *flags, "-o", tool], cwd=cls.root,
                           check=True, timeout=60)
            cls.tools.append(tool)

    def check_names(self, path):
        raw = os.fsencode(path)
        expected = sorted(os.listdir(raw))
        for tool in self.tools:
            with self.subTest(build=tool.name):
                run = subprocess.run([tool], input=raw, capture_output=True, timeout=10)
                self.assertEqual((run.returncode, run.stderr), (0, b""))
                names = run.stdout.split(b"\0")
                self.assertEqual(names.pop(), b"")
                self.assertEqual(sorted(names), expected)

    def test_empty_and_reopen(self):
        path = self.root / "empty"
        path.mkdir()
        self.check_names(path)
        (path / "now present").touch()
        self.check_names(path)

    def test_names_across_batches(self):
        path = self.root / "entries"
        path.mkdir()
        for name in (".hidden", "..more", "a\nb", "café", "x" * 255):
            (path / name).touch()
        (path / "broken").symlink_to("missing")
        (path / "sub").mkdir()
        (path / "sub/inside").touch()
        for i in range(180):
            (path / (str(i) + "y" * 199)).touch()
        self.check_names(path)

    def test_borrowed_name_survives_other_readers_and_early_cleanup(self):
        path = self.root / "read"
        path.mkdir()
        other = self.root / "other"
        other.mkdir()
        (other / "different name").touch()
        data = b"a\0b\xff"
        (path / "input file").write_bytes(data)
        for tool in self.tools:
            with self.subTest(build=tool.name):
                run = subprocess.run([tool, other], cwd=path, input=b".", capture_output=True,
                                     preexec_fn=limit_files, timeout=10)
                self.assertEqual((run.returncode, run.stdout, run.stderr), (0, data, b""))

    def test_non_utf8_path_and_entry(self):
        path = os.fsencode(self.root) + b"/\xff"
        try:
            os.mkdir(path)
        except OSError as exc:
            if exc.errno in (errno.EILSEQ, errno.EINVAL):
                self.skipTest("filesystem requires valid character sequences")
            raise
        with open(path + b"/\xfe.pel", "xb"):
            pass
        self.check_names(path)

    def test_path_errors(self):
        inputs = ((b"", errno.EINVAL), (os.fsencode(self.root) + b"\0x", errno.EINVAL),
                  (b"x" * 4096, errno.ENAMETOOLONG), (self.root / "missing", errno.ENOENT),
                  (self.root / "main.pel", errno.ENOTDIR))
        for path, code in inputs:
            for tool in self.tools:
                with self.subTest(build=tool.name, error=code):
                    run = subprocess.run([tool], input=os.fsencode(path), capture_output=True, timeout=10)
                    self.assertEqual((run.returncode, run.stdout, run.stderr),
                                     (1, b"", struct.pack("<Q", code)))

    def test_scope_and_name_lifetime(self):
        source = self.root / "invalid.pel"
        start = """use directories: open_directory, read_directory;
fn main() -> error with io {
    using dir = open_directory(".")?;
"""
        for body, message in (
            ("return dir.fd;", b"representation of 'Directory' is sealed"),
            ("let other = move(dir); return 0;", b"cannot move a borrowed record"),
            ('let other = open_directory(".")?; return 0;', b"requires a using binding"),
            ("let old = read_directory(dir)?; let new = read_directory(dir)?; return old.len();",
             b"live view"),
        ):
            source.write_text(start + body + "\n}\n")
            result = subprocess.run([PEL, "check", "--types", source], cwd=self.root,
                                    capture_output=True, timeout=30)
            self.assertEqual(result.returncode, 1, body)
            self.assertIn(message, result.stderr)


if __name__ == "__main__":
    unittest.main()
