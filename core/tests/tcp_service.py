import contextlib
from pathlib import Path
import random
import socket
import struct
import subprocess
import sys
import time


HOST = "127.0.0.1"
TIMEOUT = 5


def connect(address, receive=0):
    peer = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    try:
        peer.settimeout(TIMEOUT)
        if receive:
            peer.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, receive)
        peer.connect(address)
        return peer
    except BaseException:
        peer.close()
        raise


def expect(peer, data):
    at = 0
    while at < len(data):
        block = peer.recv(min(65536, len(data) - at))
        if not block or block != data[at : at + len(block)]:
            raise AssertionError(f"at {at} of {len(data)} bytes, received {block[:64]!r}, expected {data[at:at+64]!r}")
        at += len(block)


def ended(peer, reset=False):
    try:
        extra = peer.recv(16)
    except ConnectionResetError:
        if reset:
            return
        raise
    if extra:
        raise AssertionError(f"unexpected data before EOF {extra!r}")


def exchange(peer, data):
    peer.sendall(data)
    expect(peer, data)


@contextlib.contextmanager
def service(binary, count, width, framed=False, address=None):
    if address is None:
        with socket.socket() as reserved:
            reserved.bind((HOST, 0))
            address = reserved.getsockname()
    if address[0] != HOST or address[1] == 6379:
        raise ValueError(address)
    args = [binary, str(address[1]), str(count), str(width), str(int(framed))]
    child = subprocess.Popen(args, stdin=subprocess.DEVNULL)
    try:
        limit = time.monotonic() + TIMEOUT
        while True:
            if child.poll() is not None:
                raise RuntimeError(f"startup exited with {child.returncode}")
            try:
                control = connect(address)
                break
            except ConnectionRefusedError:
                if time.monotonic() >= limit:
                    raise TimeoutError("server did not start")
                time.sleep(0.01)
        with control:
            yield address, control
            stop = b"\xff" * 4 if framed else b"\0" if width == 1 else b"!stop\n"
            control.sendall(stop)
            status = child.wait(timeout=TIMEOUT)
            if status:
                raise RuntimeError(f"shutdown exited with {status}")
    finally:
        if child.poll() is None:
            child.kill()
        child.wait()


def lines(binary):
    count = 48
    with service(binary, count, 1024) as (address, control), contextlib.ExitStack() as stack:
        peers = [stack.enter_context(connect(address)) for _ in range(count - 1)]
        for peer in peers:
            peer.sendall(b"!count\n")
        for peer in peers:
            expect(peer, struct.pack("<Q", 0))
        with connect(address) as extra:
            ended(extra, reset=True)
        for i, peer in enumerate(peers):
            peer.sendall(b"slot-" + str(i).encode() + b"\0\xff")
        exchange(control, b"ready\n")
        for peer in reversed(peers):
            peer.sendall(b"\n!skip\n!count\n\n")
        for i, peer in enumerate(peers):
            expect(peer, b"slot-" + str(i).encode() + b"\0\xff\n" + struct.pack("<Q", 3) + b"\n")
        for peer in peers:
            peer.sendall(b"complete\npartial")
            peer.shutdown(socket.SHUT_WR)
            expect(peer, b"complete\n")
            ended(peer)
    with service(binary, 1, 1, address=address) as (_, only):
        exchange(only, b"\n" * 16)
    print(f"{count} simultaneous clients, overflow, half-closes and same-port restart")


def reuse(binary):
    width = 4096
    with service(binary, 2, width) as (address, control):
        for i in range(32):
            with connect(address) as peer:
                peer.sendall(b"!count\nfirst\n" + b"x" * (width - 13))
                expect(peer, struct.pack("<Q", 0) + b"first\n")
                exchange(control, b"advance\n")
                peer.sendall(b"x" * 12 + b"\n")
                expect(peer, b"x" * (width - 1) + b"\n")
                if i % 4 == 0:
                    peer.sendall(b"!close\n")
                elif i % 4 == 1:
                    peer.sendall(b"!bye\n")
                    expect(peer, b"!bye\n")
                elif i % 4 == 2:
                    peer.sendall(b"z" * width)
                else:
                    peer.sendall(b"unfinished")
                    peer.shutdown(socket.SHUT_WR)
                ended(peer)
    print("32 slot reuses, compacted full frames and four close paths")


def record(data):
    return struct.pack("<I", len(data)) + data


def frames(binary):
    width = 1 << 20
    random_bytes = random.Random(49).randbytes
    with service(binary, 256, 512, True) as (address, control):
        with connect(address) as peer:
            for n in (0, 1, 2, 3, 4, 7, 255, 508):
                data = record(random_bytes(n))
                for byte in data[:4]:
                    peer.sendall(bytes([byte]))
                    exchange(control, record(b"other"))
                peer.sendall(data[4:])
                expect(peer, data)
            exchange(peer, b"".join(record(random_bytes(i)) for i in range(100)))
            peer.sendall(record(b"before") + b"\x80\x00")
            peer.shutdown(socket.SHUT_WR)
            expect(peer, record(b"before"))
            ended(peer)
    with service(binary, 8, width, True) as (address, control):
        large = record(random_bytes(width - 4))
        with connect(address, 16384) as slow:
            slow.sendall(large)
            slow.setblocking(False)
            queued = 0
            try:
                while queued < 8 * width:
                    sent = slow.send(large[queued % width :])
                    if sent == 0:
                        raise AssertionError("unexpected short send")
                    queued += sent
            except BlockingIOError:
                pass
            if queued == 8 * width:
                raise AssertionError("no backpressure")
            slow.shutdown(socket.SHUT_WR)
            for i in range(64):
                exchange(control, record(random_bytes(1 + 16 * i)))
            slow.settimeout(TIMEOUT)
            for _ in range(1 + queued // width):
                expect(slow, large)
            ended(slow)
        for _ in range(16):
            with connect(address, 4096) as peer:
                peer.sendall(large)
                expect(peer, large[:16])
                peer.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
            exchange(control, record(b"still serving"))
    print("binary frames up to 1 MiB, backpressure, 64 concurrent replies and 16 resets")


if __name__ == "__main__":
    server = Path(sys.argv[1]).resolve(strict=True)
    lines(server)
    reuse(server)
    frames(server)
