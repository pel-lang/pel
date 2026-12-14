from copy import deepcopy
import hashlib
import io
from pathlib import Path
import runpy
import unittest
import zipfile


receiver = runpy.run_path(str(Path(__file__).with_name("receiver.py")))
model = receiver["model_proofs"]
reuse = receiver["reuse"]
check = receiver["check_reuse"]
audit = receiver["audit"]


def digest(value):
    return hashlib.sha256(value).hexdigest()


def bundle(files, project=b"result"):
    stream = io.BytesIO()
    with zipfile.ZipFile(stream, "w", zipfile.ZIP_DEFLATED) as archive:
        archive.writestr("program.elf", b"image")
        for name, contents in files.items():
            archive.writestr(name, contents)
        if project is not None:
            archive.writestr("proofs/0000.holproof", project)
    stream.seek(0)
    return stream


def package(*files, project=b"result"):
    return bundle({f"model/{i:04d}.holproof": data for i, data in enumerate(files)}, project)


class ReceiverTests(unittest.TestCase):
    def test_ordered_files(self):
        data = b"a" * ((1 << 20) + 3)
        proofs = model(package(data, b"b"), 3)
        self.assertEqual(proofs, [digest(data), digest(b"b")])
        self.assertEqual(proofs, model(package(data, b"b", project=b"other"), 3))
        self.assertEqual(receiver["fingerprint"](proofs), digest(("pel-model-1\n" + "".join(proofs)).encode()))

    def test_archive_shape(self):
        for stream, count in [
            (package(b"a"), 3), (package(), 1), (package(b""), 2), (package(b"a", project=None), 1),
            (bundle({"model/0001.holproof": b"x"}), 2),
            (bundle({"model/0000.holproof": b"x", "proofs/0001.holproof": b"y"}), 3),
        ]:
            with self.assertRaises(ValueError):
                model(stream, count)

    def test_model_changes(self):
        a, b = digest(b"a"), digest(b"b")
        cases = [([a, b], 0), ([a, b], 2), ([b, a], 0), ([b, a, a], 0), ([b, a, a], 3),
                 ([b, a, b], 0), ([a, b], 0), ([a, b], 2), ([a], 0)]
        counts = {str(i): len(files) + 1 for i, (files, _) in enumerate(cases)}
        result = reuse((str(i), files, n) for i, (files, n) in enumerate(cases))
        self.assertEqual(check(result, counts), 7)
        for i, (_, expected) in enumerate(cases):
            for wrong in (0 if expected else 1, counts[str(i)], False, -1):
                with self.subTest(case=i, value=wrong), self.assertRaises(ValueError):
                    altered = deepcopy(result)
                    altered["sequence"][i]["reused"] = wrong
                    check(altered, counts)

    def test_incomplete_sequence(self):
        proofs = [digest(b"one"), digest(b"two")]
        rows = reuse([("first", proofs, 0), ("last", list(reversed(proofs)), 0)])
        counts = {"first": 3, "last": 3}
        self.assertEqual(check(rows, counts), 0)
        with self.assertRaises(ValueError):
            check(rows, dict(last=3, first=3))
        with self.assertRaises(ValueError):
            check(rows, dict(first=2, last=3))
        with self.assertRaises(ValueError):
            check(rows, dict(first=3))
        changed = deepcopy(rows)
        changed["sequence"][1]["model"] = changed["sequence"][0]["model"]
        with self.assertRaises(ValueError):
            check(changed, counts)
        proofs.reverse()
        with self.assertRaises(ValueError):
            check(rows, counts)

    def test_damaged_bundle(self):
        for group in ("model", "proofs"):
            source = package(b"pel-hol-3\n", b"second", project=b"pel-hol-3\nresult")
            target = io.BytesIO()
            receiver["damaged"](source, target, group)
            with zipfile.ZipFile(source) as original, zipfile.ZipFile(target) as changed:
                self.assertEqual(original.namelist(), changed.namelist())
                for entry in original.namelist():
                    data = original.read(entry)
                    if entry == group + "/0000.holproof":
                        data = b"x" + data[1:]
                    self.assertEqual(changed.read(entry), data)

    def test_audit(self):
        trial, revisions = [dict(cases={str(i): dict(proofs=3) for i in range(n)}) for n in (10, 20)]
        names = receiver["counts_for"](trial["cases"], revisions["cases"])
        cases = reuse((name, [digest(b"a"), digest(b"b")], 2 if i else 0) for i, name in enumerate(names))
        record = dict(cases=30, reused_proofs=58, total_proofs=90, reuse=cases,
                      damaged_model_refused=True, damaged_project_refused=True)
        audit(record, trial, revisions)
        for change in (dict(cases=29), dict(total_proofs=89), dict(reused_proofs=57),
                       dict(damaged_model_refused=False), dict(damaged_project_refused=False)):
            with self.assertRaises(ValueError):
                audit(dict(record, **change), trial, revisions)


if __name__ == "__main__":
    unittest.main()
