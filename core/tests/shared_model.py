import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from author import evidence
from author.evidence import write
from offer import publish
from verify import Proof, digest


def proof(*blocks):
    return b"pel-hol-4\n" + b"".join(b"begin\n" + row + b"\n" for row in blocks) + b"end\n"


class SharedModel(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.source = self.root / "basis"
        self.source.write_bytes(b"model")
        self.part = Proof(self.source, digest(b"model"), "basis")

    def pair(self):
        result = self.root / "proof"
        shared = {}
        with publish(result) as stage:
            for i in range(2):
                package = stage / str(i) / "submission"
                package.mkdir(parents=True)
                write(package, [self.part], shared)
        a, b = (result / str(i) / "submission/000.holproof" for i in range(2))
        for target in a, b:
            self.assertFalse(target.is_symlink() or target.samefile(self.source))
            self.assertEqual(target.read_bytes(), b"model")
        return a, b

    def export(self, *parts, shared=None):
        files = []
        folder = Path(tempfile.mkdtemp(dir=self.root))
        package = folder / "submission"
        package.mkdir()
        for i, data in enumerate(parts):
            path = folder / str(i)
            path.write_bytes(data)
            files.append(Proof(path, digest(data), str(i)))
        write(package, files, shared)
        self.assertEqual([f.path.read_bytes() for f in files], list(parts))
        return [path.read_bytes() for path in sorted(package.iterdir())]

    def test_proof_dependencies_cross_files_but_seals_are_local(self):
        keep = b"define preserved 0"
        shared = b"seal 1 0"
        used = b"SEALED 1\nseal 5 0"
        named = b"SEALED 5\nlemma called 0 0"
        join = b"lemma join_def 0 0"
        outer = b"NAMED called\nseal 1 0"
        theorem = b"SEALED 1\ntheorem proved 0 0"
        parts = [
            proof(keep, shared, b"seal 2 0", used, named, join, b"SEALED 2\nlemma unused 0 0"),
            proof(b"seal 1 0", b"SEALED 1\nlemma ignored 0 0"),
            proof(outer, theorem),
        ]
        self.assertEqual(self.export(*parts), [proof(keep, shared, used, named, join), proof(outer, theorem)])

    def test_keep_original_if_any_file_is_unsupported(self):
        last = proof(b"seal 1 0", b"theorem final 0 0")
        for contents in (b"pel-hol-3\nend\n", b"pel-hol-4\nbegin\nseal 42 0\n",
                         b"pel-hol-4\nbegin\nunknown x\nend\n", b"pel-hol-4\ntheorem a\nend\n"):
            self.assertEqual(self.export(contents, last), [contents, last])
        dead = proof(b"lemma dead 0 1")
        self.assertEqual(self.export(dead), [dead])

    def test_window_seams_through_blocks_and_references(self):
        rows = b"c 0 1\n" * 83
        label = b"lemma used 0 0"
        first = b"NAMED used\n" + rows + b"seal 7 0"
        second = rows + b"SEALED 7\n" + rows + b"theorem proved 0 0"
        unused = rows + b"lemma unused 0 0"
        for width in (28, 29, 31, 41, 53, 73, 109, 221):
            with self.subTest(width=width), patch.object(evidence, "WINDOW", width):
                self.assertEqual(self.export(proof(unused, label), proof(first, unused, second)),
                                 [proof(label), proof(first, second)])

    def test_over_budget_preserves_whole_batch(self):
        dead = b"lemma unused 0 0"
        kept = b"theorem proved 0 0"
        last = proof(dead, kept)
        long_name = proof(b"NAMED " + b"x" * (evidence.MAX_LABEL + 1) + b"\n" + kept)
        self.assertEqual(self.export(long_name, last), [long_name, last])
        with patch.object(evidence, "WINDOW", 64), patch.object(evidence, "LIMIT", 2):
            for data in (proof(b"x" * 80 + b"\n" + kept), proof(kept, dead, kept),
                         proof(b"NAMED first\nNAMED second\n" + kept)):
                self.assertEqual(self.export(data, last), [data, last])

    def test_sharing_uses_selected_bytes(self):
        kept = proof(b"lemma join_def 0 0")
        shared = {}
        for name in (b"unused", b"other"):
            data = proof(b"lemma " + name + b" 0 0", b"lemma join_def 0 0")
            self.assertEqual(self.export(data, shared=shared), [kept])
        self.assertEqual(list(shared), [digest(kept)])

    def test_shared_within_the_published_bundle_only(self):
        probe = self.root / "probe"
        probe.touch()
        try:
            os.link(probe, self.root / "check", follow_symlinks=False)
        except (OSError, NotImplementedError):
            self.skipTest("hard links unavailable")
        a, b = self.pair()
        self.assertTrue(a.samefile(b))
        self.assertEqual(a.stat().st_nlink, 2)
        a.unlink()
        self.assertEqual(b.read_bytes(), b"model")

    def test_copy_when_linking_fails(self):
        with patch("os.link", side_effect=OSError):
            a, b = self.pair()
        self.assertFalse(a.samefile(b))

    def test_changed_content_needs_a_new_copy(self):
        first, second = self.pair()
        self.source.write_bytes(b"other")
        changed = Proof(self.source, digest(b"other"), "basis")
        second.unlink()
        write(second.parent, [changed], {self.part.sha: first})
        self.assertEqual(second.read_bytes(), b"other")
        self.assertEqual(first.read_bytes(), b"model")

    def test_never_overwrite_an_existing_entry(self):
        a, b = self.pair()
        b.unlink()
        b.symlink_to(self.source)
        with self.assertRaises(FileExistsError):
            write(b.parent, [self.part], {self.part.sha: a})
        self.assertEqual(self.source.read_bytes(), b"model")


if __name__ == "__main__":
    unittest.main()
