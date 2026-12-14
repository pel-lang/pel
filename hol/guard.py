import ctypes
import os
import shutil
import signal
import subprocess
import sys
import time

MEMORY = int(os.environ.get("PEL_MEMORY_MB", "4096"))
DISK = int(os.environ.get("PEL_DISK_GB", "15"))

try:
    LIBC = ctypes.CDLL("/usr/lib/libSystem.B.dylib")
except OSError:
    LIBC = None


def free_gb():
    return shutil.disk_usage(".").free / 1e9


def footprint_mb(pid, rss_kb):
    if LIBC is not None:
        buf = (ctypes.c_uint64 * 64)()
        if LIBC.proc_pid_rusage(ctypes.c_int(pid), ctypes.c_int(2), ctypes.byref(buf)) == 0:
            return max(buf[2 + 7] // (1024 * 1024), rss_kb // 1024)
    return rss_kb // 1024


def process_table():
    if sys.platform == "linux" and os.path.isdir("/proc/self"):
        page_kib = os.sysconf("SC_PAGE_SIZE") // 1024
        rows = []
        with os.scandir("/proc") as processes:
            for process in processes:
                if not process.name.isdigit():
                    continue
                try:
                    with open(process.path + "/stat", "rb") as stat:
                        fields = stat.read().rsplit(b")", 1)[1].split()
                    rows.append((int(process.name), int(fields[1]), int(fields[2]), int(fields[21]) * page_kib))
                except (FileNotFoundError, ProcessLookupError, PermissionError):
                    continue
        return rows
    r = subprocess.run(["ps", "-axo", "pid=,ppid=,pgid=,rss="], capture_output=True, text=True, check=True)
    return [tuple(map(int, line.split())) for line in r.stdout.splitlines() if len(line.split()) == 4]


def family_mb(pid):
    rows = process_table()
    family, grew = {pid}, True
    while grew:
        more = {p for p, parent, group, _ in rows if parent in family or group == pid}
        grew = not more <= family
        family |= more
    return max([footprint_mb(p, size) for p, _, _, size in rows if p in family] or [0])


def stop(child):
    try:
        os.killpg(child.pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        pass
    if child.poll() is None:
        child.kill()
    child.wait()


def main():
    if free_gb() < DISK:
        sys.exit(f"guard: less than {DISK} GB of disk space is free")
    start, peak = time.monotonic(), 0
    child = subprocess.Popen(sys.argv[1:], stdin=subprocess.DEVNULL, start_new_session=True)
    for s in (signal.SIGTERM, signal.SIGHUP, signal.SIGINT):
        signal.signal(s, lambda *_: sys.exit("guard: stopped by a signal"))
    try:
        while child.poll() is None:
            peak = max(peak, family_mb(child.pid))
            low = free_gb() < DISK
            if peak > MEMORY or low:
                sys.exit("guard: stopped, " + ("disk space is low" if low else f"over {MEMORY} MB of memory"))
            time.sleep(0.1)
    finally:
        stop(child)
    print(f"guard: peak {peak} MB, {time.monotonic() - start:.1f} s", file=sys.stderr)
    sys.exit(child.returncode)


if __name__ == "__main__":
    main()
