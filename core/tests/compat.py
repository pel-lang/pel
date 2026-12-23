import argparse
import json
import shlex
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from pathlib import Path


class Client:
    def __init__(self, port):
        self.socket = socket.create_connection(("127.0.0.1", port), 10)
        self.file = self.socket.makefile("rb")

    def close(self):
        self.file.close()
        self.socket.close()

    def send(self, parts):
        data = [b"$%d\r\n%s\r\n" % (len(p), p) for p in parts]
        self.socket.sendall(b"*%d\r\n" % len(parts) + b"".join(data))

    def read(self, order=None):
        line = self.file.readline()
        if not line:
            return "closed"
        kind, rest = line[:1].decode(), line[1:-2].decode("latin-1")
        if kind == "_" or rest == "-1" and kind in "$*":
            return "nil"
        if kind in "+-:,#(":
            return kind + rest
        if kind in "$=":
            data = self.file.read(int(rest) + 2)[:-2].decode("latin-1")
            if len(data) > 200:
                return f"{len(data)} bytes {json.dumps(data[:20])}"
            return json.dumps(data)
        if kind not in "*%~>":
            return repr(line)
        n = int(rest) * (2 if kind == "%" else 1)
        parts = [self.read() for _ in range(n)]
        if order == "pairs":
            parts = [" ".join(parts[i : i + 2]) for i in range(0, n, 2)]
        if order:
            parts.sort()
        return ("" if kind == "*" else kind) + "[" + ", ".join(parts) + "]"


def words(text):
    parts = [p.encode().decode("unicode_escape").encode("latin-1") for p in shlex.split(text)]
    return [b"x" * int(p[1:]) if p[:1] == b"%" and p[1:].isdigit() else p for p in parts]


def scenes(path):
    found = []
    for number, line in enumerate(path.read_text().splitlines(), 1):
        if line.startswith("== "):
            found.append((line[3:], []))
        elif line[:1].isdigit() and line[1:2] in tuple(">~<!=:?"):
            found[-1][1].append([number, int(line[0]), line[1], line[3:], None])
        elif line:
            step = found[-1][1][-1]
            assert step[4] is None, (number, line)
            step[4] = line
    return found


def play(port, steps, check=True):
    clients, out = {}, []
    first = Client(port)
    first.send([b"FLUSHALL"])
    assert first.read() == "+OK"
    first.close()
    try:
        for number, who, mode, text, want in steps:
            if who not in clients:
                clients[who] = Client(port)
            c = clients[who]
            if mode == "!":
                c.socket.sendall(text.encode().decode("unicode_escape").encode("latin-1"))
            elif mode != "<":
                c.send(words(text))
            if mode == "~":
                time.sleep(0.03)
                continue
            found = c.read({"=": "items", ":": "pairs"}.get(mode))
            if mode == "?":
                found = found[:1]
            out.append((number, found))
            if check and found != want:
                return f"line {number}: {text[:80]}\n  want  {want}\n  found {found}", out
    finally:
        for c in clients.values():
            c.close()
    return None, out


def start(command, port):
    host = subprocess.Popen([*command, "--port", str(port)], stdout=subprocess.DEVNULL)
    for _ in range(1000):
        try:
            Client(port).close()
            return host
        except OSError:
            if host.poll() is not None:
                break
            time.sleep(0.02)
    host.kill()
    raise SystemExit("the server does not start")


def free():
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def record(path, command):
    port = free()
    host = start(command, port)
    lines = [x for x in path.read_text().splitlines() if not x or x[:3] == "== " or x[0].isdigit()]
    path.write_text("\n".join(lines) + "\n")
    for _, steps in scenes(path):
        for number, reply in play(port, steps, False)[1]:
            lines[number - 1] += "\n" + reply
    host.kill()
    host.wait()
    path.write_text("\n".join(lines) + "\n")


def main():
    options = argparse.ArgumentParser()
    options.add_argument("server")
    options.add_argument("--only", default="")
    options.add_argument("--record", action="store_true", help="write the replies of this server")
    options = options.parse_args()
    path = Path(__file__).with_name("compat.txt")
    if options.record:
        return record(path, [options.server, "--save", ""])
    found = [s for s in scenes(path) if options.only in s[0]]
    redis = shutil.which("redis-server")
    folder = tempfile.TemporaryDirectory()
    servers = [[options.server]] + [[redis, "--save", "", "--dir", folder.name]] * (redis is not None)
    bad = 0
    for command in servers:
        port = free()
        host = start(command, port)
        for name, steps in found:
            try:
                fault, _ = play(port, steps)
            except OSError as error:
                fault = repr(error)
            if host.poll() is not None:
                fault = f"the server ended with {host.returncode}"
            if fault:
                print(f"{Path(command[0]).name}: {name}: {fault}")
                bad += 1
                if host.poll() is not None:
                    break
        host.kill()
        host.wait()
    print(f"{len(found)} scenes, {bad} faults")
    return min(bad, 1)


if __name__ == "__main__":
    sys.exit(main())
