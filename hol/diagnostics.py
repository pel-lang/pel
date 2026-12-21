from pathlib import Path
import subprocess
import tempfile


OMITTED = b"\n... output omitted ...\n"
ERROR = b"error: "


def excerpt(*logs, limit=16384, markers=(), keep_short=False):
    overlap = max([len(ERROR), *(len(needle) for _, needle in markers)]) - 1
    head = tail = carry = b""
    size = 0
    find_error = not keep_short or sum(log.seek(0, 2) for log in logs) + len(logs) - 1 > limit
    kinds = set()
    for log in logs:
        log.seek(0)
        separate = carry and not carry.endswith(b"\n")
        while block := log.read(16384):
            if separate:
                block = b"\n" + block
                separate = False
            window = carry + block
            kinds.update(name for name, needle in markers if needle in window)
            if find_error:
                start = window.find(ERROR)
                if start >= 0:
                    find_error = False
                    head = tail = b""
                    size = 0
                    block = window[start:]
            carry = window[-overlap:]
            size += len(block)
            head += block[:limit - len(head)]
            tail = (tail + block)[-limit:]
    head = head.decode(errors="replace").encode()
    if size <= limit and len(head) <= limit:
        return head.decode().strip(), kinds
    end = (limit - len(OMITTED)) // 4
    head = head[:limit - len(OMITTED) - end]
    tail = tail.decode(errors="replace").encode().rstrip()[-end:]
    if b"\n" in head[len(head) // 2:]:
        head = head.rsplit(b"\n", 1)[0]
    if b"\n" in tail[:len(tail) // 2]:
        tail = tail.split(b"\n", 1)[1]
    tail = b"\n".join(tail.rsplit(b"\n", 6)[-6:])
    return (head.rstrip() + OMITTED + tail.lstrip()).decode(errors="ignore").strip(), kinds


def capture(command, *, output=True, limit=16384, **kwargs):
    with tempfile.TemporaryFile() as stdout, tempfile.TemporaryFile() as stderr:
        child = subprocess.run(command, stdout=stdout, stderr=stderr, **kwargs)
        if child.returncode:
            message, _ = excerpt(stdout, stderr, limit=limit, keep_short=True)
            return None, message or f"{Path(command[0]).name} returned {child.returncode}"
        stdout.seek(0)
        return stdout.read() if output else b"", None
