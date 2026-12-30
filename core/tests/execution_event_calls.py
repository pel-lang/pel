import json
from pathlib import Path
import platform
import subprocess
import tempfile
import unittest

TESTS = Path(__file__).resolve().parent
PEL = TESTS.parents[1] / "bin/pel"
ORDER = """use system;

fn emit(data: &[u8]) -> error with io {
    let (_, code) = write(OUTPUT, data);
    return code;
}

pub fn run(args: &[u8], room: &mut [u8]) -> usize with io {
    if room.len() < 2 { return 0; }
    room[0] = 65;
    room[1] = 66;
    let first = emit(room[0..1]);
    let second = emit(room[1..2]);
    if first != 0 || second != 0 { return 0; }
    return 0;
}
"""


ROUTE = """use system;

spec fn counted(cells: &[u64]) -> bool {
    if cells.len() > 0 { cells[0] <= cells.len() } else { false }
}

inline fn choose(cells: &[u64], i: usize, last: bool) -> u64
    requires counted(cells) == true
{
    if i >= cells.len() { return 0; }
    let cell = cells[i];
    if cell & 255 == 4 && last { return 1; }
    return cell;
}

pub fn route(cells: &[u64], data: &mut [u8]) -> usize with io
    requires counted(cells) == true
{
    for i in 0..data.len() {
        let value = choose(cells, i, i + 1 == data.len());
        data[i] = value & 255;
    }
    let (n, code) = write(OUTPUT, data);
    if code != 0 { return 0; }
    return n;
}
"""


class EventCalls(unittest.TestCase):
    def command(self, *args, status=0):
        result = subprocess.run([PEL, *args], capture_output=True, timeout=240)
        self.assertEqual(result.returncode, status, (result.stdout, result.stderr))
        if "--json" in args:
            return json.loads(result.stdout)

    def test_guarded_word_reads_between_writes_keep_the_input_view(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            src, obj, proof = root / "route.pel", root / "route.o", root / "proof"
            src.write_text(ROUTE)
            build = ("build", src, "route", "--system", "linux", "--library", "-o", obj)
            claim = (src, "route", "--events", "--object", obj, "--json")
            self.command(*build)
            self.command("check", *claim, "--out", proof)
            got = self.command("verify", proof, *claim, "--python")
            self.assertTrue(got["receipt"]["Python"])
            for changed in (
                ROUTE.replace("== 4 && last", "== 4 || last"),
                ROUTE.replace("data[i] = value & 255", "data[i] = 0"),
                ROUTE.replace("return n;", "return 0;"),
                ROUTE.replace("write(OUTPUT", "write(ERRORS"),
            ):
                src.write_text(changed)
                stale = self.command("verify", proof, *claim, status=1)
                self.assertFalse(stale["accepted"])
            self.command(*build)
            src.write_text(ROUTE)
            stale = self.command("verify", proof, *claim, status=1)
            self.assertIn("submitted bytes differ", stale["reason"])
            src.write_text(ROUTE.replace("i >= cells.len()", "i > cells.len()"))
            failed = self.command("check", src, "route", "--events", "--json", status=1)
            self.assertIn("cannot prove", failed["reason"])

    def test_relay_caller_in_a_program(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            src, program, proof = root / "host.pel", root / "host", root / "proof"
            text = (TESTS / "relay.pel").read_text().replace("pub fn run(", "fn run(")
            text += """
pub fn host(args: &[u8], room: &mut [u8]) -> usize with io {
    return run(args, room);
}
"""
            src.write_text(text)
            self.command("build", src, "host", "--isolate", "run", "-o", program)
            claim = (src, "run", "--events", "--entry", "host", "--program", program, "--json")
            made = self.command("check", *claim, "--out", proof)
            got = self.command("verify", proof, *claim, "--python")
            self.assertTrue(got["receipt"]["Python"])
            self.assertEqual(got["receipt"]["Linked"], made["receipt"]["Linked"])
            self.assertEqual(got["program_status"], "open")
            self.assertEqual(got["program"]["name"], "run")
            for changed in (
                text.replace("room[0..n]", "room[0..0]"),
                text.replace("return 1;", "return 2;"),
            ):
                src.write_text(changed)
                stale = self.command("verify", proof, *claim, status=1)
                self.assertIn("does not prove this contract", stale["reason"])

    def test_table_bytes_in_the_disk_server_usage_request(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            source = TESTS.parent / "examples/disk_server.pel"
            program, proof = root / "server", root / "proof"
            self.command("build", source, "disk_server", "--system", "linux", "--isolate", "usage", "-o", program)
            claim = (source, "usage", "--events", "--prefixes", "--entry", "disk_server", "--program", program, "--json")
            made = self.command("check", *claim, "--out", proof)
            got = self.command("verify", proof, *claim, "--python")
            self.assertTrue(got["receipt"]["Python"])
            self.assertEqual(got["receipt"]["Linked"], made["receipt"]["Linked"])
            self.assertEqual(got["scope"], "event-prefixes")
            self.assertEqual(got["program_status"], "open")
            data = bytearray(program.read_bytes())
            start = got["program"]["at"]
            end = start + got["program"]["bytes"]
            at = data.index(b"usage: disk_server", start, end)
            data[at] ^= 1
            program.write_bytes(data)
            stale = self.command("verify", proof, *claim, status=1)
            self.assertFalse(stale["accepted"])

    def test_helper_must_check_the_range_for_every_read(self):
        with tempfile.TemporaryDirectory() as folder:
            src = Path(folder) / "overread.pel"
            text = (TESTS / "relay.pel").read_text()
            src.write_text(text.replace("room[0..n]", "room[0..n+1]"))
            bad = self.command("check", src, "run", "--events", "--json", status=1)
            self.assertIn("cannot prove range (n + 1 <= room.len())", bad["reason"])

    def test_same_status_different_helper_calls(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            src, obj, proof = root / "order.pel", root / "run.o", root / "proof"
            src.write_text(ORDER)
            build = ("build", src, "run", "--library", "-o", obj)
            claim = (src, "run", "--events", "--object", obj, "--json")
            self.command(*build)
            self.command("check", *claim, "--out", proof)
            got = self.command("verify", proof, *claim, "--python")
            self.assertTrue(got["receipt"]["Python"])
            swapped = ORDER.replace("first = emit(room[0..1])", "first = emit(room[1..2])")
            swapped = swapped.replace("second = emit(room[1..2])", "second = emit(room[0..1])")
            if platform.machine().lower() in ("arm64", "aarch64"):
                for text, expected in ((ORDER, b"AB"), (swapped, b"BA")):
                    src.write_text(text)
                    self.command("build", src, "run", "-o", root / "run")
                    self.assertEqual(subprocess.check_output([root / "run"], timeout=10), expected)
            for changed in (ORDER.replace("write(OUTPUT", "write(ERRORS"), swapped):
                src.write_text(changed)
                stale = self.command("verify", proof, *claim, status=1)
                self.assertIn("does not prove this contract", stale["reason"])
            self.command(*build)
            src.write_text(ORDER)
            stale = self.command("verify", proof, *claim, status=1)
            self.assertIn("submitted bytes differ", stale["reason"])


if __name__ == "__main__":
    unittest.main()
