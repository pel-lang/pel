import contextlib
from pathlib import Path
import platform
import re
import signal
import socket
import struct
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import used_files


CORE = Path(__file__).resolve().parents[1]
KEYS = (b"data", b"n", b"removed", b"added", b"untouched")
BEFORE = (b"original\0", b"41", b"delete me", None, b"always")
AFTER = (bytes(range(256)) * 48, b"42", None, b"", b"always")
CASES = (
    ("control", b"c", rb"D+HS", -signal.SIGKILL, ("after",)),
    ("data-error", b"d", rb"d(?:HS)?", 1, ("before",)),
    ("partial-data", b"p", rb"p", 72, ("before",)),
    ("record-error", b"h", rb"D+h", 1, ("before",)),
    ("partial-record", b"t", rb"D+t", 72, ("before",)),
    ("sync-error", b"s", rb"D+Hs", 1, ("before", "after")),
    ("after-sync", b"x", rb"D+HS", 72, ("after",)),
)


def build(out, tool):
    path = CORE / "examples/disk_server.pel"
    subprocess.run(
        [tool, "select", path, "disk_server", out, *used_files(path, "macos")],
        check=True,
    )
    subprocess.run([tool, "compile", out / "chosen.pel", out], check=True)
    words = [w for (w,) in struct.iter_unpack("<I", (out / "body.bin").read_bytes())]
    selected = {154: 0, 92: 0}
    for i, word in enumerate(words):
        if word & ~0x1FFFE0 != 0xD4000001:
            continue
        if i == 0 or words[i - 1] & ~0x1FFFE0 != 0xD2800010:
            raise AssertionError(f"missing syscall number before instruction {i}")
        call = words[i - 1] >> 5 & 65535
        if call in selected:
            selected[call] += 1
            words[i] = 0xD4200000
    if not all(selected.values()):
        raise AssertionError(selected)
    assembly = out / "body.s"
    source = ".text\n.p2align 4\n.globl _disk_server\n_disk_server:\n"
    assembly.write_text(source + "".join(f".long {word:#x}\n" for word in words))
    host = Path(__file__).with_suffix(".c")
    exe = out / "interrupted"
    subprocess.run(
        ["cc", "-Wall", "-Wextra", "-Werror", "-O2", host, assembly, "-o", exe],
        check=True,
    )
    return exe


def array(parts):
    data = [b"*%d\r\n" % len(parts)]
    for part in parts:
        data.append(
            b"$-1\r\n" if part is None else b"$%d\r\n" % len(part) + part + b"\r\n"
        )
    return b"".join(data)


def read(peer, size):
    data = bytearray()
    while len(data) < size:
        block = peer.recv(size - len(data))
        if not block:
            break
        data.extend(block)
    return bytes(data)


def ask(peer, command, expected):
    peer.sendall(array(command))
    reply = read(peer, len(expected))
    if reply != expected:
        raise AssertionError(
            f"{command[0]!r} answered {reply[:80]!r}, expected {expected[:80]!r}"
        )


@contextlib.contextmanager
def service(exe, path):
    with socket.socket() as reserve:
        reserve.bind(("127.0.0.1", 0))
        address = reserve.getsockname()
    if address[1] == 6379:
        raise ValueError(address)
    args = [exe, path, str(address[1]), "1"]
    with subprocess.Popen(
        args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE
    ) as child:
        try:
            deadline = time.monotonic() + 5
            while True:
                if child.poll() is not None:
                    raise AssertionError(
                        f"startup failed: {child.returncode}, {child.stderr.read()!r}"
                    )
                try:
                    peer = socket.create_connection(address, timeout=5)
                    break
                except ConnectionRefusedError:
                    if time.monotonic() > deadline:
                        raise TimeoutError(f"cannot connect to {address}")
                    time.sleep(0.01)
            with peer:
                yield child, peer
        finally:
            if child.poll() is None:
                child.kill()
            child.wait(timeout=5)


def snapshot(peer):
    peer.sendall(array((b"MGET", *KEYS)))
    values = []
    with peer.makefile("rb") as response:
        if response.readline(32) != b"*%d\r\n" % len(KEYS):
            raise AssertionError("expected one bulk reply per key")
        for key in KEYS:
            line = response.readline(32)
            if line == b"$-1\r\n":
                values.append(None)
                continue
            if not re.fullmatch(rb"\$[0-9]+\r\n", line):
                raise AssertionError(f"{key!r}: unexpected bulk size {line!r}")
            size = int(line[1:-2])
            if size > len(AFTER[0]):
                raise AssertionError(f"{key!r}: oversized value {size}")
            body = response.read(size + 2)
            if len(body) != size + 2 or not body.endswith(b"\r\n"):
                raise AssertionError(f"{key!r}: truncated reply")
            values.append(body[:-2])
    return tuple(values)


def trial(server, instrumented, folder, name, mode, pattern, exit_code, allowed):
    path = folder / name
    with service(instrumented, path) as (child, peer):
        initial = [b"MSET"]
        for key, value in zip(KEYS, BEFORE):
            if value is not None:
                initial.extend([key, value])
        ask(peer, initial, b"+OK\r\n")
        ask(peer, (b"MGET", *KEYS), array(BEFORE))
        ask(peer, (b"MULTI",), b"+OK\r\n")
        for command in (
            (b"SET", KEYS[0], AFTER[0]),
            (b"INCR", KEYS[1]),
            (b"DEL", KEYS[2]),
            (b"SET", KEYS[3], AFTER[3]),
        ):
            ask(peer, command, b"+QUEUED\r\n")
        child.stdin.write(mode)
        child.stdin.flush()
        if mode == b"c":
            ask(peer, (b"EXEC",), b"*4\r\n+OK\r\n:42\r\n:1\r\n+OK\r\n")
            child.kill()
        else:
            peer.sendall(array((b"EXEC",)))
            reply = peer.recv(64)
            if reply:
                raise AssertionError(f"{name} replied to interrupted EXEC: {reply!r}")
        status = child.wait(timeout=5)
        trace = child.stdout.read()
        if not re.fullmatch(pattern, trace) or status != exit_code:
            raise AssertionError(
                f"{name}: status {status}, trace {trace!r}, stderr {child.stderr.read()!r}"
            )
    with service(server, path) as (_, peer):
        actual = snapshot(peer)
        state = (
            "before" if actual == BEFORE else "after" if actual == AFTER else "mixed"
        )
        if state not in allowed:
            preview = [None if item is None else item[:30] for item in actual]
            raise AssertionError(f"{name} recovered {state}, values {preview!r}")
        ask(peer, (b"DBSIZE",), b":4\r\n")
    print(f"{name} {trace.decode()} exit {status}, recovered {state}", flush=True)


def main():
    if sys.platform != "darwin" or platform.machine() != "arm64":
        raise SystemExit("native macOS arm64 required")
    server = Path(sys.argv[1]).resolve(strict=True)
    tool = (
        Path(sys.argv[2])
        if len(sys.argv) > 2
        else CORE.parent / "target/release/pel-core"
    )
    with tempfile.TemporaryDirectory() as folder:
        out = Path(folder)
        instrumented = build(out, tool)
        for case in CASES:
            trial(server, instrumented, out, *case)
    print(f"{len(CASES)} interrupted-commit histories")


if __name__ == "__main__":
    main()
