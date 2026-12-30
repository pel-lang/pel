import errno
import hashlib
import json
from pathlib import Path
import random
import resource
import signal
import struct
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"
PROJECT = ROOT / "examples/store"
KEEP = ["--keep-call", "record_size", "--keep-call", "first_difference"]
MISSING = b"store: key not found\n"
TRUNCATED = b"store: truncated log\n"
MALFORMED = b"store: malformed log\n"


def record(tag, key, value=b""):
    return struct.pack("<cII", tag, len(key), len(value)) + key + value + b"~"


def io_error(code):
    return b"store: I/O or resource error %d\n" % code


class Store(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.work = Path(directory.name)
        cls.tools = [cls.work / "default", cls.work / "ordinary", cls.work / "direct"]
        for tool, flags in zip(cls.tools, ([], ["--without-search"], KEEP), strict=True):
            subprocess.run([PEL, "build", PROJECT, *flags, "-o", tool, "--objects", tool.with_suffix(".parts")],
                           cwd=cls.work, check=True, timeout=60)

    def invoke(self, *args, data=b"", output=b"", error=b"", **options):
        result = subprocess.run(args, cwd=self.work, input=data, capture_output=True, timeout=10, **options)
        self.assertEqual(result.returncode, int(bool(error)), (args, result.stderr))
        self.assertEqual(result.stdout, output, args)
        self.assertEqual(result.stderr, error, args)

    def test_reopen_after_every_operation(self):
        for tool in self.tools:
            with self.subTest(tool=tool.name):
                path = tool.with_suffix(".db")
                self.invoke(tool, "init", path)
                state = {}
                log = bytearray(b"PEL1")
                self.assertEqual(path.read_bytes(), log)

                def edit(command, key, value=b""):
                    if command == "put":
                        self.invoke(tool, command, path, key, data=value)
                        state[key] = value
                        log.extend(record(b"P", key, value))
                    elif key not in state:
                        self.invoke(tool, command, path, key, error=MISSING)
                    elif command == "del":
                        self.invoke(tool, command, path, key)
                        del state[key]
                        log.extend(record(b"D", key))
                    else:
                        self.invoke(tool, command, path, key, output=state[key])
                    self.assertEqual(path.read_bytes(), log)

                edit("get", b"k")
                edit("put", b"k", b"first")
                edit("put", b"k", b"")
                edit("get", b"k")
                edit("del", b"k")
                edit("del", b"k")
                edit("put", b"k", b"again\0~\xff")
                edit("get", b"k")
                rng = random.Random(80371)
                keys = [b"k", b"kk", b"K", b"\r\n", b"\xff", b"a b", b"x" * 4096, b"x" * 4095 + b"y"]
                for _ in range(120):
                    op = rng.choice(["put", "put", "get", "del"])
                    edit(op, rng.choice(keys), rng.randbytes(rng.randrange(2048)) if op == "put" else b"")
                for key in keys:
                    edit("get", key)
                for size in (65535, 65536, 65537):
                    edit("put", b"large", rng.randbytes(size))
                    edit("get", b"large")

    def test_validate_entire_file_before_output_or_append(self):
        good = b"PEL1" + record(b"P", b"k", b"old")
        cases = [(good[:i], TRUNCATED) for i in range(4)]
        for tail in (record(b"P", b"k", b"\0~\xff"), record(b"D", b"k")):
            cases.extend((good + tail[:i], TRUNCATED) for i in range(1, len(tail)))
            cases.append((good + tail[:-1] + b"!", MALFORMED))
        cases.append((b"PEL2", MALFORMED))
        cases.append((good + b"P" + b"\xff" * 8, TRUNCATED))
        for tail in (record(b"?", b"k"), record(b"P", b""), record(b"P", b"a\0b"), record(b"D", b"k", b"x")):
            cases.append((good + tail, MALFORMED))
        for tool in self.tools:
            path = tool.with_suffix(".damaged")
            for data, error in cases:
                path.write_bytes(data)
                for command in ("get", "put", "del"):
                    with self.subTest(tool=tool.name, command=command, data=data):
                        self.invoke(tool, command, path, b"k", data=b"ignored", error=error)
                        self.assertEqual(path.read_bytes(), data)

    def test_failed_writes(self):
        initial = b"PEL1" + record(b"P", b"k", b"old")

        def interrupt():
            signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
            _, hard = resource.getrlimit(resource.RLIMIT_FSIZE)
            resource.setrlimit(resource.RLIMIT_FSIZE, (len(initial) + 11, hard))

        for tool in self.tools:
            with self.subTest(tool=tool.name):
                path = tool.with_suffix(".partial")
                for command in ("put", "get", "del"):
                    self.invoke(tool, command, path, "k", error=io_error(errno.ENOENT))
                self.assertFalse(path.exists())
                path.write_bytes(initial)
                self.invoke(tool, "init", path, error=io_error(errno.EEXIST))
                self.assertEqual(path.read_bytes(), initial)
                self.invoke(tool, "put", path, "k", data=b"interrupted", preexec_fn=interrupt,
                            error=io_error(errno.EFBIG))
                partial = path.read_bytes()
                self.assertTrue(partial.startswith(initial) and len(partial) > len(initial))
                self.invoke(tool, "get", path, "k", error=TRUNCATED)
                self.invoke(tool, "put", path, "k", data=b"retry", error=TRUNCATED)
                self.assertEqual(path.read_bytes(), partial)

    def test_invalid_arguments(self):
        for tool in self.tools:
            path = tool.with_suffix(".invalid")
            path.write_bytes(b"PEL1")
            for args in ([], ["put", path], ["put", path, ""], ["init", path, "key"],
                         ["get", path, "key", "extra"], ["unknown", path, "key"]):
                result = subprocess.run([tool, *args], cwd=self.work, input=b"v", capture_output=True, timeout=10)
                self.assertEqual((result.returncode, result.stdout), (1, b""), args)
                self.assertTrue(result.stderr, args)
                self.assertEqual(path.read_bytes(), b"PEL1")

    def test_linked_results(self):
        def pel(*args, status=0):
            result = subprocess.run([PEL, *args, "--json"], cwd=self.work, capture_output=True, timeout=180)
            self.assertEqual(result.returncode, status, (result.stdout[-600:], result.stderr[-600:]))
            return json.loads(result.stdout)

        app = self.tools[2]
        obj = app.with_suffix(".parts") / "pel.program.o"
        proof = self.work / "proof"
        names = ["record_size", "first_difference"]
        pages = [PROJECT / (name + ".peli") for name in names]
        report = pel("check", PROJECT, *names, *KEEP, "--exact-result", "--out", proof)
        self.assertEqual(report["program_status"], "open")
        for item in report["components"]:
            self.assertTrue(item["exact_result"] and item["component"]["accepted"])
            self.assertGreater(item["direct_branches"], 0)
            self.assertFalse(item.get("inlined"))

        def verify(program, declarations, status=0):
            result = pel("verify", proof, *declarations, "--object", obj, "--program", program, status=status)
            self.assertEqual(result["accepted"], status == 0)
            self.assertEqual([part["symbol"] for part in result["components"]], names)
            return [part["component"] for part in result["components"]]

        accepted = verify(app, pages)
        for page, part in zip(pages, accepted, strict=True):
            self.assertEqual(part["receipt"]["Interface"], hashlib.sha256(page.read_bytes()).hexdigest())
            self.assertEqual(part["receipt"]["Linked"], hashlib.sha256(app.read_bytes()).hexdigest())
        changes = [("result == key + value + 1", "result == key + value"), ("a[j] == b[j]", "a[j] != b[j]")]
        for i, (before, after) in enumerate(changes):
            altered = pages.copy()
            altered[i] = self.work / pages[i].name
            altered[i].write_text(pages[i].read_text().replace(before, after))
            mixed = verify(app, altered, status=1)
            self.assertFalse(mixed[i]["accepted"])
            self.assertNotIn("receipt", mixed[i])
            self.assertTrue(mixed[1 - i]["accepted"])

        source = self.work / "changed.pel"
        source.write_text((PROJECT / "main.pel").read_text().replace("return key + value + 1;", "return key + value;"))
        stale = self.work / "changed"
        subprocess.run([PEL, "build", source, *KEEP, "-o", stale], cwd=self.work, check=True, timeout=60)

        def refused(candidate):
            size, difference = verify(candidate, pages, status=1)
            self.assertFalse(size["accepted"])
            self.assertNotIn("receipt", size)
            self.assertTrue(difference["accepted"])
            self.assertEqual(difference["receipt"]["Linked"], hashlib.sha256(candidate.read_bytes()).hexdigest())
            return size["reason"]

        reason = refused(stale)
        if stale.read_bytes().startswith(b"\x7fELF") and "expected an ELF function of the proved size" in reason:
            self.assertIn("cannot place 'record_size'", reason)
        else:
            self.assertIn("linked bytes differ", reason)

        edited = self.work / "edited"
        data = bytearray(app.read_bytes())
        data[report["components"][0]["component"]["program"]["at"]] ^= 1
        edited.write_bytes(data)
        self.assertIn("linked bytes differ", refused(edited))


if __name__ == "__main__":
    unittest.main()
