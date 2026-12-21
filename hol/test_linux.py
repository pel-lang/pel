import ctypes
import errno
import json
import os
from pathlib import Path
import runpy
import shutil
import stat
import tempfile
import unittest
from unittest.mock import patch


LINUX = runpy.run_path(str(Path(__file__).with_name("linux.py")))


class GuestInputs(unittest.TestCase):
    def test_application_uses_the_installed_dependencies(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            kit = root / "kit"
            examples = kit / "share/pel/examples"
            for name in ("recordpair", "recordio"):
                shutil.copytree(Path(__file__).resolve().parents[1] / "examples" / name, examples / name,
                                ignore=shutil.ignore_patterns("build"))
            fixture = examples / "recordio/records.peli"
            fixture.write_bytes(fixture.read_bytes() + b"\n")
            files = {}
            sample = dict(Name="paired", File=None)
            policy = root / "policy"
            policy.write_bytes(b"retained")
            build = "recordpair", False, policy, {}, b"lock", b"review", "paired"
            disk = root / "guest"
            LINUX["build_plan"](disk, files, [sample], kit, [build], {})
            plan, = json.loads(files["builds.json"])
            project = disk / plan["Source"].lstrip("/")
            self.assertEqual((project / "records.peli").read_bytes(), fixture.read_bytes())
            self.assertEqual((project / "main.pel").read_bytes(), (examples / "recordpair/main.pel").read_bytes())
            self.assertFalse((project / "build").exists())
            self.assertFalse((examples / "recordpair/records.peli").exists())
            self.assertEqual(files["build-0.policy"], policy.read_bytes())

    def test_independent_kits_keep_bytes_and_modes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            kit = root / "one kit"
            disk = root / "guest"
            disk.mkdir()
            kit.mkdir()
            source = kit / "body"
            source.write_bytes(b"proof")
            source.chmod(0o751)
            (kit / "alias").symlink_to("body")
            os.link(source, kit / "second")
            entry = kit, source, dict(linked=[])
            LINUX["link_plan"](disk, {}, {}, source, [entry, entry])
            copies = [disk / f"libraries-{i}" / name for i in range(2) for name in ("alias", "body", "second")]
            self.assertEqual(len({p.stat().st_ino for p in [source, *copies]}), 7)
            for copy in copies:
                self.assertFalse(copy.is_symlink())
                self.assertEqual(copy.read_bytes(), b"proof")
                self.assertEqual(stat.S_IMODE(copy.stat().st_mode), 0o751)
            copies[1].write_bytes(b"changed")
            self.assertEqual(source.read_bytes(), b"proof")
            self.assertEqual(copies[4].read_bytes(), b"proof")
            source.write_bytes(b"later")
            self.assertEqual(copies[0].read_bytes(), b"proof")
            self.assertEqual(copies[4].read_bytes(), b"proof")

    def test_fallback_preserves_copy_semantics(self):
        copy = LINUX["guest_copy"]
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "input"
            source.write_bytes(b"proof")
            for reason in (None, errno.EXDEV, errno.ENOTSUP):
                def unsupported(*args):
                    ctypes.set_errno(reason)
                    return -1
                dest = Path(tmp) / str(reason)
                with patch.dict(copy.__globals__, CLONE=unsupported if reason else None):
                    self.assertEqual(copy(source, dest), dest)
                self.assertFalse(source.samefile(dest))
                self.assertEqual(dest.read_bytes(), source.read_bytes())

    def test_clone_errors_do_not_replace_existing_data(self):
        def full(*args):
            ctypes.set_errno(errno.ENOSPC)
            return -1
        copy = LINUX["guest_copy"]
        with tempfile.TemporaryDirectory() as tmp, patch.dict(copy.__globals__, CLONE=full):
            source = Path(tmp) / "input"
            dest = Path(tmp) / "destination"
            source.write_bytes(b"proof")
            dest.write_bytes(b"previous")
            with self.assertRaises(OSError) as error:
                copy(source, dest)
            self.assertEqual(error.exception.errno, errno.ENOSPC)
            self.assertEqual(dest.read_bytes(), b"previous")


if __name__ == "__main__":
    unittest.main()
