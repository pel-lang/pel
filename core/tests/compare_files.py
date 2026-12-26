from pathlib import Path
import os
import random
import subprocess
import sys
import tempfile
import threading


def check(program):
    cases = 0
    rng = random.Random(947113)
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        first = root / "a file"
        second = root / "b"
        missing = root / "missing"

        def run(expected, *args):
            nonlocal cases
            result = subprocess.run([program, *args], cwd=work, capture_output=True, timeout=10)
            assert (result.returncode, result.stdout, result.stderr) == (expected, b"", b""), (args, result)
            cases += 1

        first.write_bytes(b"")
        second.write_bytes(b"")
        run(2)
        run(2, first)
        run(2, first, second, first)
        run(2, missing, second)
        run(2, first, missing)
        run(2, root, second)
        run(2, first, root)
        for n in (0, 1, 7, 255, 32767, 32768, 32769, 65536, 65537, 262145):
            left = rng.randbytes(n)
            first.write_bytes(left)
            run(0, first, first)
            for right in (left, left + b"\0", left[:-1]):
                second.write_bytes(right)
                run(int(left != right), first, second)
                run(int(left != right), second, first)
            for at in sorted({0, n // 2, n - 1, 32767, 32768, 65535, 65536}):
                if 0 <= at < n:
                    right = bytearray(left)
                    right[at] ^= 128
                    second.write_bytes(right)
                    run(1, first, second)
        for _ in range(32):
            left = rng.randbytes(rng.randrange(196608))
            at = rng.randrange(len(left) + 1)
            right = left[:at] + rng.randbytes(rng.choice([0, 1, len(left) - at]))
            first.write_bytes(left)
            second.write_bytes(right)
            run(int(left != right), first, second)

        first.unlink()
        second.unlink()
        os.mkfifo(first)
        os.mkfifo(second)

        def write(path, data, width):
            with path.open("wb", buffering=0) as out:
                while data:
                    data = data[out.write(data[:width]) :]

        for different in (False, True):
            left = rng.randbytes(65536 + 53)
            right = left[:-1] + bytes([left[-1] ^ int(different)])
            a = threading.Thread(target=write, args=(first, left, 73), daemon=True)
            b = threading.Thread(target=write, args=(second, right, 8173), daemon=True)
            a.start()
            b.start()
            run(int(different), first, second)
            for worker in (a, b):
                worker.join(timeout=5)
                assert not worker.is_alive()
    print(f"{cases} file comparisons")
    assert cases >= 144


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
