import os
import shutil
import subprocess
import sys
import time

MEMORY = int(os.environ.get("PEL_MEMORY_MB", "4096"))
DISK = int(os.environ.get("PEL_DISK_GB", "15"))


def free_gb():
    return shutil.disk_usage(".").free / 1e9


def rss_mb(pid):
    r = subprocess.run(["ps", "-axo", "pid=,ppid=,rss="], capture_output=True, text=True)
    rows = [tuple(map(int, line.split())) for line in r.stdout.splitlines() if len(line.split()) == 3]
    family, grew = {pid}, True
    while grew:
        more = {p for p, parent, _ in rows if parent in family}
        grew = not more <= family
        family |= more
    return max([size for p, _, size in rows if p in family] or [0]) // 1024


def main():
    if free_gb() < DISK:
        sys.exit(f"guard: less than {DISK} GB of disk space is free")
    start, peak = time.time(), 0
    child = subprocess.Popen(sys.argv[1:], stdin=subprocess.DEVNULL)
    try:
        while child.poll() is None:
            peak = max(peak, rss_mb(child.pid))
            low = free_gb() < DISK
            if peak > MEMORY or low:
                sys.exit("guard: stopped, " + ("disk space is low" if low else f"over {MEMORY} MB of memory"))
            time.sleep(0.1)
    finally:
        if child.poll() is None:
            child.kill()
            child.wait()
    print(f"guard: peak {peak} MB, {time.time() - start:.1f} s", file=sys.stderr)
    sys.exit(child.returncode)


main()
