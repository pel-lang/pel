import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import component
import pel
import program
from verify import ROOT, SYSTEM, sources


RELAY = """use system;

pub fn relay(packet: &mut [u8]) -> usize with io {
    let (n, error) = read(INPUT, packet);
    if error != 0 { return 1; }
    let (m, failed) = write(OUTPUT, packet[0..n]);
    if failed != 0 { return 2; }
    if m != n { return 3; }
    return 0;
}
"""


class FixedRoom(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)
        self.file = self.work / "program.pel"
        self.file.write_text(RELAY)
        self.exe = self.work / "relay"

    def build(self, *args, system="linux", out=None, failure=None):
        path = out or self.exe
        command = [ROOT / "bin/pel", "build", self.file, "relay", "--system", system, "-o", path, *args]
        result = subprocess.run(command, capture_output=True, timeout=60)
        if failure is not None:
            self.assertNotEqual(result.returncode, 0, result)
            self.assertIn(failure, result.stderr.decode())
            return
        self.assertEqual(result.returncode, 0, result)
        return path.read_bytes()

    def test_exact_segments_and_full_symbol_on_the_library_bytes(self):
        obj = self.build("--library", out=self.work / "relay.o")
        _, body = component.extract(obj, "relay")
        for size in (1, 65535, 65536, 0x12345678, 0xFFFFFFFF):
            with self.subTest(size=size):
                data = self.build("--room", f"packet={size}")
                self.assertTrue(os.access(self.exe, os.X_OK))
                self.assertEqual(data[:7], b"\x7fELF\x02\x01\x01")
                size_rx = 0x1018 + len(body)
                sections = (size_rx + 7) & ~7
                header = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)
                self.assertEqual(header, (2, 183, 1, 0x401000, 64, sections, 0, 64, 56, 3, 64, 5, 4))
                segments = list(struct.iter_unpack("<IIQQQQQQ", data[64:232]))
                self.assertEqual(segments, [
                    (1, 5, 0, 0x400000, 0x400000, size_rx, size_rx, 65536),
                    (0x6474E551, 6, 0, 0, 0, 0, 0, 16),
                    (1, 6, 0, 0x10000000, 0x10000000, 0, size, 65536),
                ])
                self.assertEqual(data[232:4096], bytes(4096 - 232))
                words = struct.unpack_from("<6I", data, 4096)
                self.assertEqual(words, (
                    0xD2A20000, 0xD2800001 + (size % 65536) * 32,
                    0xF2A00001 + (size // 65536) * 32, 0x94000003, 0xD2800BC8, 0xD4000001,
                ))
                self.assertEqual(data[0x1018:size_rx], body)
                self.assertEqual(component.extract(data, "relay", True), (0x1018, body))
                self.assertLess(len(data), size_rx + 512)

    def test_overlapping_code_is_rejected_before_writing_the_image(self):
        class Large:
            def __len__(self):
                return 0x10000000

        with self.assertRaisesRegex(ValueError, "below the fixed room"):
            program.linux(Large(), [("packet", 1, 1, False)], self.work, fixed_entry="relay")

    def test_room_errors_and_unestablished_requirements(self):
        self.build(failure="--room packet=BYTES")
        self.build("--room", "room=1", failure="unknown room")
        self.build("--room", "packet=0", failure="4294967295")
        self.build("--room", "packet=4294967296", failure="4294967295")
        self.build("--room", "packet=1", system="macos", failure="--system linux")
        self.assertFalse(self.exe.exists())
        original = self.build("--room", "packet=123")
        for condition in ("packet.len() != 123", "packet[0] == 1", "packet[123] == 0", "io.got > 0"):
            with self.subTest(condition=condition):
                self.file.write_text(RELAY.replace("with io {", f"with io\n    requires {condition}\n{{"))
                self.build("--room", "packet=123", failure="requires")
                self.assertEqual(self.exe.read_bytes(), original)
        guard = "packet.len() == 123, io.got == 0, forall i in 0..packet.len(): packet[i] == 0"
        self.file.write_text(RELAY.replace("with io {", f"with io\n    requires {guard}\n{{"))
        self.assertEqual(self.build("--room", "packet=123"), original)

    def test_resident_changes_recheck_the_contract_and_layout(self):
        hot = self.work / "hot"
        room = {"packet": 257}
        edited = RELAY.replace("return 2;", "return 42;")
        legacy = edited.replace("relay(packet:", "relay(args: &[u8], packet:")
        with program.Builder("relay", "linux", room, "", ()) as session:
            def update(text):
                self.file.write_text(text)
                session.build(sources(self.file, "linux"), self.work, hot, False)
                image = hot.read_bytes()
                self.assertEqual(image, self.build("--room", f"packet={room['packet']}"))
                return image

            original = update(RELAY)
            changed = update(edited)
            self.assertNotEqual(original, changed)
            with self.assertRaisesRegex(program.Unfit, "requires"):
                update(edited.replace("with io {", "with io\n    requires packet.len() == 258\n{"))
            self.assertEqual(hot.read_bytes(), changed)
            room["packet"] = 258
            self.assertNotEqual(changed, update(edited))
            self.assertEqual(struct.unpack_from("<H", update(legacy), 56), (2,))
            room["packet"] = 257
            self.assertEqual(original, update(RELAY))

    def test_discovery_and_isolated_symbols(self):
        self.file.write_text(RELAY + "\npub fn legacy(args: &[u8]) -> usize with io { return args.len(); }\n")
        self.assertCountEqual(pel.programs(self.file, "linux"), ["relay", "legacy"])
        self.assertEqual(pel.programs(self.file, "macos"), ["legacy"])
        self.file.write_text("""fn larger(n: usize) -> usize { return n + 1; }
pub fn relay(packet: &mut [u8]) -> usize with io { return larger(packet.len()); }
""")
        data = self.build("--room", "packet=8", "--isolate", "larger")
        offset, body = component.extract(data, "larger", True)
        self.assertGreater(offset, 0x1018)
        self.assertGreater(len(body), 0)

    def test_stream_success_and_failure(self):
        if SYSTEM == "linux":
            self.build("--room", "packet=257")
        else:
            obj = self.work / "relay.o"
            self.build("--library", system=SYSTEM, out=obj)
            main = self.work / "main.c"
            main.write_text('#include "relay.h"\nint main(void) { unsigned char packet[257] = {0}; return relay(packet, 257); }\n')
            subprocess.run(["cc", main, obj, "-o", self.exe], check=True)
        for message in (b"", b"PA\x00CK\xffET", b"long" * 75):
            result = subprocess.run([self.exe, "ignored"], input=message, capture_output=True, timeout=5)
            self.assertEqual((result.returncode, result.stdout), (0, message[:257]))
        with (self.work / "write_only").open("wb") as stream:
            failed = subprocess.run([self.exe], stdin=stream, capture_output=True, timeout=5)
            self.assertEqual((failed.returncode, failed.stdout), (1, b""))
        with self.file.open("rb") as stream:
            failed = subprocess.run([self.exe], input=b"data", stdout=stream, timeout=5)
            self.assertEqual(failed.returncode, 2)


if __name__ == "__main__":
    unittest.main()
