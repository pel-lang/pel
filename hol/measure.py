import os
from pathlib import Path
import runpy
import signal
import subprocess
import sys
import threading
import time

guard = runpy.run_path(str(Path(__file__).with_name("guard.py")))


def group_kib(pid, rows):
    family = {pid}
    while True:
        children = {p for p, parent, group, _ in rows if parent in family or group == pid}
        if children <= family:
            return sum(rss for p, _, _, rss in rows if p in family)
        family.update(children)


def measure(command, *, log, env, cwd, timeout=3600, interval=0.05):
    done = threading.Event()
    peak = samples = 0
    errors = []

    def stop_group(sig):
        try:
            os.killpg(child.pid, sig)
        except ProcessLookupError:
            pass

    def watch():
        nonlocal peak, samples
        try:
            while not done.is_set():
                rows = guard["process_table"]()
                peak = max(peak, group_kib(child.pid, rows))
                samples += 1
                if time.monotonic() - start > timeout:
                    raise ValueError(f"timeout after {timeout} seconds")
                if guard["free_gb"]() < guard["DISK"]:
                    raise ValueError("insufficient free disk space")
                done.wait(interval)
        except Exception as error:
            errors.append(str(error))
            stop_group(signal.SIGTERM)
            if not done.wait(1):
                stop_group(signal.SIGKILL)

    load = os.getloadavg()
    with log.open("wb") as output:
        start = time.monotonic()
        child = subprocess.Popen(command, cwd=cwd, env=env, start_new_session=True, stdin=subprocess.DEVNULL,
                                 stdout=output, stderr=subprocess.STDOUT)
        sampler = threading.Thread(target=watch, daemon=True)
        sampler.start()
        try:
            _, status, usage = os.wait4(child.pid, 0)
            elapsed = time.monotonic() - start
            child.returncode = os.waitstatus_to_exitcode(status)
        finally:
            done.set()
            if child.returncode is None:
                stop_group(signal.SIGTERM)
                try:
                    child.wait(timeout=1)
                except subprocess.TimeoutExpired:
                    stop_group(signal.SIGKILL)
                    child.wait()
            sampler.join()
    if errors:
        raise ValueError(f"{log}: {errors[0]}")
    rss = usage.ru_maxrss / (1024 if sys.platform == "darwin" else 1)
    return dict(status=child.returncode, wall_s=round(elapsed, 6),
                cpu_s=round(usage.ru_utime + usage.ru_stime, 6), user_s=round(usage.ru_utime, 6),
                system_s=round(usage.ru_stime, 6), samples=samples, sample_interval_s=interval,
                group_rss_mib=round(peak / 1024, 3), maxrss_mib=round(rss / 1024, 3),
                peak_mib=round(max(peak, rss) / 1024, 3), load=list(load))
