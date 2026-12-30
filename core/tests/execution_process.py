import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

TESTS = Path(__file__).resolve().parent
PEL = TESTS.parents[1] / "bin/pel"
HEAD = TESTS.parent / "examples/head_bytes.pel"
SOURCE = """use system;

pub fn send(buf: &mut [u8]) -> usize with io
    requires buf.len() == 65539, buf[0] == 0, buf[65538] == 0
{
    let (_, code) = write(OUTPUT, buf);
    if code != 0 { return 1; }
    return 0;
}
"""


def digest(data):
    return hashlib.sha256(data).hexdigest()


class ProgramEntry(unittest.TestCase):
    def command(self, *args, status=0):
        result = subprocess.run([PEL, *args], capture_output=True, timeout=240)
        self.assertEqual(result.returncode, status, (result.stdout, result.stderr))
        if "--json" in args:
            return json.loads(result.stdout)
        return result.stdout.decode()

    def test_entry_to_exit_with_partial_transfers(self):
        with tempfile.TemporaryDirectory() as folder:
            proof, prog = Path(folder) / "proof", Path(folder) / "head"
            build = ("build", HEAD, "run", "--system", "linux", "-o", prog, "--room")
            built = self.command(*build, "room=4096")
            self.assertIn("run --process --program", built)
            claim = (HEAD, "run", "--process", "--program", prog, "--json")
            receipt = self.command("check", *claim, "--without", "haste", "--out", proof)
            got = self.command("verify", proof, *claim, "--python")
            self.assertTrue(got["receipt"]["Python"])
            elf = prog.read_bytes()
            end = int.from_bytes(elf[96:104], "little")
            for result in (receipt, got):
                self.assertEqual(result["scope"], "process")
                self.assertEqual(result["program_status"], "entry-to-exit-request")
                self.assertEqual(result["system"]["history"], "unused-model-fields-omitted")
                self.assertEqual(result["entry"]["size"], 4096)
                self.assertEqual(result["entry"]["bytes"], end - 4096)
                self.assertEqual(result["receipt"]["Room"], 4096)
                self.assertEqual(result["receipt"]["Text"], digest(elf[4096:end]))
                self.assertEqual(result["receipt"]["Image"], digest(elf[4120:end]))
                self.assertEqual(result["receipt"]["Linked"], digest(elf))
            for name, offset in (
                ("entry", 24), ("segment flags", 68), ("stack", 124),
                ("room length", 216), ("padding", 360), ("room address", 4097),
                ("branch", 4108), ("exit number", 4113), ("trap", 4116), ("body", 4120),
            ):
                with self.subTest(name):
                    changed = bytearray(elf)
                    changed[offset] ^= 1
                    prog.write_bytes(changed)
                    stale = self.command("verify", proof, *claim, status=1)
                    self.assertFalse(stale["accepted"])
            self.command(*build, "room=65536")
            self.assertEqual(prog.read_bytes()[4120:end], elf[4120:end])
            self.assertFalse(self.command("verify", proof, *claim, status=1)["accepted"])

    def test_initial_command_line(self):
        source = TESTS.parent / "examples/argv_bytes.pel"
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            proof, prog = root / "proof", root / "argv_bytes"
            src = root / "argv_bytes.pel"
            original = source.read_text()
            src.write_text(original)
            self.command("build", src, "argv_bytes", "--system", "linux", "--fixed-start", "-o", prog)
            claim = (src, "argv_bytes", "--process", "--program", prog, "--json")
            made = self.command("check", *claim, "--out", proof)
            got = self.command("verify", proof, *claim, "--python")
            self.assertTrue(got["receipt"]["Python"])
            elf = prog.read_bytes()
            end = int.from_bytes(elf[96:104], "little")
            for r in (made, got):
                self.assertEqual(r["entry"]["arguments"], "linux-initial-stack-through-last-nul")
                self.assertEqual(r["entry"]["rooms"], [])
                self.assertEqual(r["entry"]["application"], 4198512)
                self.assertEqual(r["receipt"]["Room"], 1)
                self.assertEqual(r["receipt"]["Image"], digest(elf[4120:end]))
                self.assertEqual(r["receipt"]["Text"], digest(elf[4096:end]))
                self.assertEqual(r["receipt"]["Linked"], digest(elf))
            for name, at in (("jump", 4096), ("first pointer", 4124), ("last pointer", 4140),
                             ("scan", 4160), ("application", 4208)):
                with self.subTest(name):
                    other = bytearray(elf)
                    other[at] ^= 1
                    prog.write_bytes(other)
                    self.assertFalse(self.command("verify", proof, *claim, status=1)["accepted"])
            prog.write_bytes(elf)
            src.write_text(original.replace("OUTPUT", "ERRORS"))
            self.assertFalse(self.command("verify", proof, *claim, status=1)["accepted"])
            src.write_text(original.replace("with io {", "with io requires args.len() > 0 {"))
            self.assertFalse(self.command("check", *claim, status=1)["accepted"])

    def test_disjoint_rooms_after_arguments(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            src, prog, proof = root / "send.pel", root / "send", root / "proof"
            original = """use system;

pub fn send(args: &[u8], a: &mut [u8], b: &mut [u8]) -> usize with io
    requires a.len() == 17, b.len() == 65540, a[0] == 0, b[65539] == 0
{
    if args.len() == 0 { return 1; }
    a[0] = args[0];
    b[0] = args[args.len() - 1];
    let (_, x) = write(OUTPUT, a[0..1]);
    if x != 0 { return 2; }
    let (_, y) = write(OUTPUT, b[0..1]);
    if y != 0 { return 3; }
    return 0;
}
"""
            src.write_text(original)
            self.command("build", src, "send", "--system", "linux", "--fixed-start", "-o", prog)
            claim = (src, "send", "--process", "--prefixes", "--program", prog, "--json")
            made = self.command("check", *claim, "--out", proof)
            got = self.command("verify", proof, *claim, "--python")
            self.assertTrue(got["receipt"]["Python"])
            for r in (made, got):
                self.assertEqual(r["scope"], "process-prefixes")
                self.assertEqual(r["entry"]["rooms"], [17, 65540])
                self.assertEqual(r["receipt"]["Room"], 65557)
            elf = prog.read_bytes()
            for name, at in (("partition", 4100), ("room register", 4180), ("length", 4192)):
                with self.subTest(name):
                    changed = bytearray(elf)
                    changed[at] ^= 1
                    prog.write_bytes(changed)
                    self.assertFalse(self.command("verify", proof, *claim, status=1)["accepted"])
            prog.write_bytes(elf)
            src.write_text(original.replace("b[65539] == 0", "b[65539] == 1"))
            self.assertFalse(self.command("check", *claim, status=1)["accepted"])

    def test_initial_room_conditions(self):
        with tempfile.TemporaryDirectory() as folder:
            src, prog = Path(folder) / "send.pel", Path(folder) / "send"
            src.write_text(SOURCE)
            self.command("build", src, "send", "--room", "buf=65539", "--system", "linux", "-o", prog)
            check = ("check", src, "send", "--process", "--program", prog, "--json")
            self.assertEqual(self.command(*check)["receipt"]["Room"], 65539)
            for bad in ("buf[0] == 1", "buf[65539] == 0"):
                src.write_text(SOURCE.replace("buf[0] == 0", bad))
                self.assertFalse(self.command(*check, status=1)["accepted"])
            src.write_text(SOURCE.replace("buf[0] == 0", "buf[0] == 1"))
            partial = self.command("check", src, "send", "--events", "--program", prog, "--json")
            self.assertEqual(partial["program_status"], "open")
            self.assertNotIn("Text", partial["receipt"])

    def test_streaming_filter_covers_requests_without_claiming_termination(self):
        source = TESTS.parent / "examples/uncrlf.pel"
        with tempfile.TemporaryDirectory() as folder:
            proof, prog = Path(folder) / "proof", Path(folder) / "filter"
            self.command("build", source, "uncrlf", "--system", "linux",
                         "--room", "room=65536", "-o", prog)
            program = (source, "uncrlf", "--program", prog, "--json")
            claim = (*program, "--process", "--prefixes")
            made = self.command("check", *claim, "--out", proof)
            got = self.command("verify", proof, *claim, "--python")
            self.assertTrue(got["receipt"]["Python"])
            for result in (made, got):
                self.assertEqual(result["scope"], "process-prefixes")
                self.assertEqual(result["program_status"], "entry-request-prefixes")
                self.assertEqual(result["system"]["progress"], "next-request-or-return")
                self.assertEqual(result["system"]["history"],
                                 "physical-calls-without-private-history-clauses")
                self.assertEqual(result["receipt"]["Room"], 65536)
                self.assertEqual(result["receipt"]["Linked"], digest(prog.read_bytes()))
            for flags in (("--process",), ("--events", "--prefixes")):
                with self.subTest(flags=flags):
                    other = self.command("verify", proof, *program, *flags, status=1)
                    self.assertFalse(other["accepted"])
            self.assertFalse(self.command("check", *program, "--process", status=1)["accepted"])

    def test_prefixes_bind_the_order_of_requests_inside_a_loop(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            src, obj, proof = root / "relay.pel", root / "relay.o", root / "proof"
            text = """use system;

pub fn relay(room: &mut [u8]) -> usize with io
    requires room.len() > 0
{
    loop {
        let (_, x) = write(OUTPUT, room);
        let (_, y) = write(ERRORS, room);
        if x != 0 || y != 0 { return 27; }
    }
}
"""
            src.write_text(text)
            build = ("build", src, "relay", "--system", "macos", "--library", "-o", obj)
            claim = (src, "relay", "--events", "--prefixes", "--object", obj, "--json")
            self.command(*build)
            made = self.command("check", *claim, "--out", proof)
            got = self.command("verify", proof, *claim, "--python")
            self.assertTrue(got["receipt"]["Python"])
            self.assertEqual(got["scope"], "event-prefixes")
            self.assertEqual(got["receipt"]["Image"], made["receipt"]["Image"])
            src.write_text(text.replace("OUTPUT", "ERRORS", 1))
            self.command(*build)
            other = self.command("verify", proof, *claim, status=1)
            self.assertFalse(other["accepted"])


if __name__ == "__main__":
    unittest.main()
