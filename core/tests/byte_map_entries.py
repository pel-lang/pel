from pathlib import Path
import random
import struct
import subprocess
import tempfile
import unittest


PEL = Path(__file__).resolve().parents[2] / "bin/pel"
SOURCE = """use byte_map: ByteMap, byte_map, get, insert, length, remove, visit;
use vector: Vector, vector, append, items;
use file: File, create_file, write_file;
use io: read_all, write_all;
use process: argument, argument_count;

fn save(file: &mut File, key: &[u8], value: &[u8]) -> error with io {
    let mut sizes = local_array[u8](8);
    sizes[0: le u32] = key.len();
    sizes[4: le u32] = value.len();
    write_file(file, sizes)?;
    write_file(file, key)?;
    write_file(file, value)?;
    return 0;
}

fn snapshots(path: &[u8]) -> error with io {
    using file = create_file(path)?;
    let mut map = byte_map[Buffer[u8]]()?;
    let data = read_all(0)?;
    let mut size = local_array[u8](4);
    let mut pos = 0;
    while pos < data.len() {
        let tag = data[pos];
        pos = pos + 1;
        if tag == 0 {
            size[0: le u32] = length(map);
            write_file(file, size)?;
            visit[Buffer[u8], File, fn save](map, file)?;
        } else {
            let width = data[pos: le u32];
            pos = pos + 4;
            let key = data[pos..pos + width];
            pos = pos + width;
            if tag == 1 {
                let n = data[pos: le u32];
                pos = pos + 4;
                let mut value = allocate[u8](n)?;
                for i in 0..n { value[i] = data[pos + i]; }
                pos = pos + n;
                insert(map, key, move(value))?;
            } else {
                let old = remove(map, key)?;
            }
        }
    }
    return 0;
}

struct State {
    seen: Vector[u8],
    limit: usize,
}

fn collect(state: &mut State, key: &[u8], value: &usize) -> error with alloc {
    if key.len() != 1 || key[0] != value { return 22; }
    append(state.seen, key[0])?;
    if items(state.seen).len() == state.limit { return 73; }
    return 0;
}

fn attempt(map: &ByteMap[usize], limit: usize) -> error with io {
    let mut state = State { seen: vector[u8]()?, limit: limit };
    let mut status = 0;
    match try visit[usize, State, fn collect](map, state) {
        ok {}
        error(code) { status = code; }
    }
    let mut header = local_array[u8](2);
    header[0] = status;
    header[1] = items(state.seen).len();
    write_all(1, header)?;
    write_all(1, items(state.seen))?;
    return 0;
}

fn main() -> error with io {
    if argument_count() != 0 {
        let path = argument(0)?;
        snapshots(path)?;
        return 0;
    }
    let mut map = byte_map[usize]()?;
    let mut key = local_array[u8](1);
    for i in 0..79 {
        key[0] = i;
        insert(map, key, i)?;
    }
    let some(last) = get(map, key) else { return 1; };
    attempt(map, 1)?;
    attempt(map, 17)?;
    attempt(map, 79)?;
    attempt(map, 80)?;
    if last != 78 { return 1; }
    return 0;
}
"""


class ByteMapEntries(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.root = Path(directory.name)
        source = cls.root / "main.pel"
        source.write_text(SOURCE)
        cls.tools = [cls.root / "default", cls.root / "ordinary"]
        for tool, flags in zip(cls.tools, ([], ["--without-search"]), strict=True):
            subprocess.run([PEL, "build", source, *flags, "-o", tool], cwd=cls.root, check=True, timeout=60)

    def test_owned_values_and_reused_slots(self):
        commands = bytearray()
        model = {}
        snapshots = []

        def put(key, value):
            commands.extend(struct.pack("<BI", 1, len(key)) + key + struct.pack("<I", len(value)) + value)
            model[key] = value

        def remove(key):
            commands.extend(struct.pack("<BI", 2, len(key)) + key)
            del model[key]

        def save():
            commands.append(0)
            snapshots.append(model.copy())

        save()
        keys = [b"", b"\0", b"\0\xff\r\n", b"x", b"x\0", b"\xff" * 513]
        keys.extend(b"prefix" + struct.pack("<I", i) for i in range(300))
        rng = random.Random(6741)
        for i, key in enumerate(keys):
            put(key, rng.randbytes(i % 61))
            if i in (0, 7, 8, 15, 16, 63, 64, 255, 256):
                save()
        put(b"\0", bytes(range(256)) * 257)
        put(b"x", b"")
        save()
        for key in keys[::2]:
            remove(key)
        save()
        for key in keys[1::4]:
            put(key, b"update\0" + key)
        for key in keys[::4]:
            put(key, b"again")
        save()
        for key in tuple(model):
            remove(key)
        save()
        for key in reversed(keys):
            put(key, key[::-1])
        save()
        save()
        for i in range(513 - len(keys)):
            put(b"extra" + struct.pack("<I", i), rng.randbytes(7))
        save()
        for key in tuple(model)[:-1]:
            remove(key)
        save()

        for tool in self.tools:
            with self.subTest(tool=tool.name):
                path = tool.with_suffix(".bin")
                subprocess.run([tool, path], input=commands, check=True, timeout=20)
                data = path.read_bytes()
                pos = 0
                for expected in snapshots:
                    count, = struct.unpack_from("<I", data, pos)
                    pos += 4
                    self.assertEqual(count, len(expected))
                    actual = {}
                    for _ in range(count):
                        k, n = struct.unpack_from("<II", data, pos)
                        pos += 8
                        key = data[pos:pos + k]
                        self.assertNotIn(key, actual)
                        actual[key] = data[pos + k:pos + k + n]
                        pos += k + n
                    self.assertEqual(actual, expected)
                self.assertEqual(pos, len(data))

    def test_stop_on_first_error_then_revisit(self):
        for tool in self.tools:
            result = subprocess.run([tool], capture_output=True, timeout=10)
            self.assertEqual((result.returncode, result.stderr), (0, b""))
            pos = 0
            for status, count in [(73, 1), (73, 17), (73, 79), (0, 79)]:
                self.assertEqual(result.stdout[pos:pos + 2], bytes([status, count]))
                pos += 2
                seen = result.stdout[pos:pos + count]
                self.assertEqual(len(set(seen)), count)
                self.assertTrue(all(key < 79 for key in seen))
                pos += count
            self.assertEqual(pos, len(result.stdout))

    def test_read_only_entries_and_disjoint_state(self):
        base = """use byte_map: ByteMap, byte_map, visit, insert;

fn update(state: &mut ByteMap[Buffer[u8]], key: &[u8], value: &[u8]) -> error with alloc {
    insert(state, key, allocate[u8](0)?)?;
    return 0;
}

fn main() -> error with io {
    let mut map = byte_map[Buffer[u8]]()?;
    let mut other = byte_map[Buffer[u8]]()?;
    visit[Buffer[u8], ByteMap[Buffer[u8]], fn update](map, other)?;
    return 0;
}
"""
        source = self.root / "access.pel"
        for before, after, reason in [
            ("", "", None),
            ("map, other", "map, map", b"conflicting arguments"),
            ("key: &[u8]", "key: &mut [u8]", b"incompatible input types"),
            ("value: &[u8]", "value: &mut [u8]", b"incompatible input types"),
            ("value: &[u8]", "value: &[Buffer[u8]]", b"incompatible input types"),
            ("value: &[u8]", "value: Buffer[u8]", b"incompatible input types"),
            ("insert(state", "key[0] = 0; insert(state", b"write through shared slice"),
            ("insert(state", "value[0] = 0; insert(state", b"write through shared slice"),
            ("insert(state", "let old = take(value[0]); insert(state", b"write through shared slice"),
            ("insert(state", "let old = take(value); insert(state", b"take requires a mutable place"),
        ]:
            source.write_text(base.replace(before, after))
            result = subprocess.run([PEL, "check", "--types", source], cwd=self.root, capture_output=True, timeout=30)
            self.assertEqual(result.returncode, int(reason is not None), (after, result.stderr))
            if reason:
                self.assertIn(reason, result.stderr)


if __name__ == "__main__":
    unittest.main()
