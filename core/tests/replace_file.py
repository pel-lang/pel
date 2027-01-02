import errno
import json
import os
from pathlib import Path
import resource
import select
import signal
import stat
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
PROGRAM = r"""use digits: format_uint;
use file: File, create_with, replace_with, publish_new, publish_replace, write_file, write_all_at;
use io: read_all, write_all;
use process: argument;

fn equal(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() { return false; }
    for i in 0..a.len() {
        if a[i] != b[i] { return false; }
    }
    return true;
}

fn reject(out: &mut File, data: &[u8]) -> error with io {
    write_file(out, data)?;
    return 1234;
}

struct Batch { data: Buffer[u8], sent: usize }

fn send(out: &mut File, batch: &mut Batch) -> error with io {
    write_file(out, batch.data)?;
    batch.sent = batch.data.len();
    return 0;
}

fn drain(out: &mut File, data: &mut Buffer[u8]) -> error with io {
    write_file(out, data)?;
    resize(data, 0)?;
    return 0;
}

fn paused(out: &mut File, offsets: &[usize]) -> error with io {
    write_all_at(out, offsets[0], "tail")?;
    write_all(1, "ready\n")?;
    let prefix = read_all(0)?;
    write_all_at(out, 0, prefix)?;
    return 0;
}

fn run() -> error with io {
    let mode = argument(0)?;
    let path = argument(1)?;
    if equal(mode, "pause") {
        let mut offsets = local_array[usize](1);
        offsets[0] = 6;
        publish_replace[usize, fn paused](path, offsets)?;
        return 0;
    }
    let mut data = read_all(0)?;
    if equal(mode, "batch") {
        let mut batch = Batch { data: move(data), sent: 0 };
        create_with[&mut Batch, fn send](path, batch)?;
        if batch.sent != batch.data.len() { return 98; }
    } else if equal(mode, "drain") {
        replace_with[&mut Buffer[u8], fn drain](path, data)?;
        if data.len() != 0 { return 99; }
    } else if equal(mode, "new") {
        publish_new[u8, fn write_file](path, data)?;
    } else if equal(mode, "fail") {
        publish_replace[u8, fn reject](path, data)?;
    } else if equal(mode, "invalid") {
        publish_replace[u8, fn write_file]("victim\0extra", data)?;
    } else if equal(mode, "replace") {
        publish_replace[u8, fn write_file](path, data)?;
    } else {
        return 22;
    }
    return 0;
}

fn main() -> error with io {
    match try run() {
        ok { return 0; }
        error(code) {
            let mut digits = local_array[u8](20);
            let n = format_uint(digits, code, 10)?;
            write_all(2, digits[..n])?;
            return code;
        }
    }
}
"""


class ReplaceFile(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build = tempfile.TemporaryDirectory()
        cls.addClassCleanup(build.cleanup)
        root = Path(build.name)
        (root / "main.pel").write_text(PROGRAM)
        cls.exe = root / "publish"
        report = root / "open.json"
        subprocess.run([ROOT / "bin/pel", "build", root, "-o", cls.exe, "--obligations", report],
                       check=True, cwd=root, timeout=60)
        cls.calls = json.loads(report.read_bytes())["functions"]

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.work = Path(folder.name)

    def invoke(self, path, data=b"", mode="replace", error=0, **options):
        result = subprocess.run([self.exe, mode, path], cwd=self.work, input=data, umask=0,
                                capture_output=True, timeout=10, **options)
        self.assertEqual(result.returncode, int(error != 0), result.stderr)
        self.assertEqual(result.stdout, b"")
        self.assertEqual(result.stderr, str(error).encode() if error else b"")

    def test_host_obligations(self):
        for name in ("fsync", "close"):
            self.assertEqual(self.calls[name], {"kind": "host", "abi": "posix", "status": "open",
                                               "calls": []})
        for name, pointers in (("rename", [0, 1]), ("link", [0, 1]), ("unlink", [0]), ("mkstemp", [0])):
            self.assertEqual(self.calls[name], {"kind": "host", "abi": "posix", "status": "open",
                                               "pointer_args": pointers, "calls": []})

    def test_writers_borrow_records_and_owners(self):
        dest = self.work / "batch"
        self.invoke(dest, b"first", "batch")
        self.invoke(dest, b"other", "batch", errno.EEXIST)
        self.assertEqual(dest.read_bytes(), b"first")
        self.invoke(dest, b"last", "drain")
        self.assertEqual(dest.read_bytes(), b"last")
        self.assertEqual(list(self.work.iterdir()), [dest])

    def test_create_and_replace(self):
        dest = self.work / "data file"
        for data in (bytes(range(256)) * 1025, b"", b"x\0y"):
            self.invoke(dest.name, data)
            self.assertEqual(dest.read_bytes(), data)
            self.assertEqual(stat.S_IMODE(dest.stat().st_mode), 0o600)
            self.assertEqual(list(self.work.iterdir()), [dest])

    def test_old_reader_and_link_survive_rename(self):
        folder = self.work / "nested"
        folder.mkdir()
        dest = folder / ".pel.Abc123"
        alias = folder / "alias"
        dest.write_bytes(b"original")
        dest.chmod(0o644)
        os.link(dest, alias)
        with dest.open("rb") as old, subprocess.Popen(
            [self.exe, "pause", dest], cwd=self.work, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            stderr=subprocess.PIPE, umask=0
        ) as child:
            try:
                self.assertTrue(select.select([child.stdout], [], [], 10)[0])
                self.assertEqual(child.stdout.readline(), b"ready\n")
                self.assertEqual(dest.read_bytes(), b"original")
                stage, = set(folder.iterdir()) - {dest, alias}
                self.assertEqual(stage.read_bytes(), b"\0" * 6 + b"tail")
                self.assertEqual(stat.S_IMODE(stage.stat().st_mode), 0o600)
                staged = stage.stat().st_ino
                self.assertEqual(child.communicate(b"prefix", timeout=10), (b"", b""))
                self.assertEqual(child.returncode, 0)
            finally:
                if child.poll() is None:
                    child.kill()
            self.assertEqual(old.read(), b"original")
            self.assertEqual(os.fstat(old.fileno()).st_ino, alias.stat().st_ino)
        self.assertEqual(alias.read_bytes(), b"original")
        self.assertEqual(dest.read_bytes(), b"prefixtail")
        self.assertEqual(dest.stat().st_ino, staged)
        self.assertEqual(stat.S_IMODE(dest.stat().st_mode), 0o600)
        self.assertEqual(set(folder.iterdir()), {dest, alias})

    def test_writer_failure_preserves_target(self):
        dest = self.work / "target"
        self.invoke(dest, b"partial", "fail", 1234)
        self.assertEqual(list(self.work.iterdir()), [])
        dest.write_bytes(b"original")
        before = dest.stat().st_ino
        self.invoke(dest, b"partial", "fail", 1234)
        self.assertEqual(dest.read_bytes(), b"original")
        self.assertEqual(dest.stat().st_ino, before)
        self.assertEqual(list(self.work.iterdir()), [dest])

    def test_partial_write_failure(self):
        def limit():
            signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
            _, hard = resource.getrlimit(resource.RLIMIT_FSIZE)
            resource.setrlimit(resource.RLIMIT_FSIZE, (3, hard))

        dest = self.work / "target"
        dest.write_bytes(b"original")
        self.invoke(dest, b"replacement", error=errno.EFBIG, preexec_fn=limit)
        self.assertEqual(dest.read_bytes(), b"original")
        self.assertEqual(list(self.work.iterdir()), [dest])

    def test_directory_refuses_rename(self):
        dest = self.work / "directory"
        dest.mkdir()
        child = dest / "child"
        child.write_bytes(b"original")
        self.invoke(dest, b"replacement", error=errno.EISDIR)
        self.assertEqual(child.read_bytes(), b"original")
        self.assertEqual(list(self.work.iterdir()), [dest])

    def test_symlink_entry(self):
        dest = self.work / "link"
        target = self.work / "target"
        for exists in (False, True):
            if exists:
                target.write_bytes(b"original")
            dest.symlink_to(target.name)
            self.invoke(dest, b"exclusive", "new", errno.EEXIST)
            self.assertTrue(dest.is_symlink())
            self.invoke(dest, b"replacement")
            self.assertFalse(dest.is_symlink())
            self.assertEqual(dest.read_bytes(), b"replacement")
            dest.unlink()
            self.assertEqual(target.exists(), exists)
            if exists:
                self.assertEqual(target.read_bytes(), b"original")
        self.assertEqual(list(self.work.iterdir()), [target])

    def test_bad_paths(self):
        dest = self.work / "victim"
        dest.write_bytes(b"original")
        self.invoke("", error=errno.EINVAL)
        self.invoke("victim/", error=errno.EINVAL)
        self.invoke("absent/file", error=errno.ENOENT)
        self.invoke(dest, b"bad", "invalid", errno.EINVAL)
        self.assertEqual(dest.read_bytes(), b"original")
        self.assertEqual(list(self.work.iterdir()), [dest])

    def test_new_remains_exclusive(self):
        dest = self.work / "existing"
        self.invoke(dest, b"one", "new")
        self.invoke(dest, b"two", "new", errno.EEXIST)
        self.assertEqual(dest.read_bytes(), b"one")
        self.assertEqual(list(self.work.iterdir()), [dest])


if __name__ == "__main__":
    unittest.main()
