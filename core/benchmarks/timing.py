import ctypes
import os
from pathlib import Path
import runpy
import signal
import subprocess
import sys
import threading
import time

guard = runpy.run_path(str(Path(__file__).resolve().parents[2] / "hol/guard.py"))


def group_kib(pid, rows):
    family = {pid}
    while True:
        children = {p for p, parent, group, _ in rows if parent in family or group == pid}
        if children <= family:
            return sum(rss for p, _, _, rss in rows if p in family)
        family.update(children)


def darwin_pids(kind, pid):
    count = 32
    while True:
        ids = (ctypes.c_int * count)()
        size = ctypes.sizeof(ids)
        used = guard["LIBC"].proc_listpids(kind, pid, ids, size)
        if used < 0 or used % ctypes.sizeof(ctypes.c_int):
            raise OSError("cannot sample process list")
        if used < size:
            return set(ids[:used // ctypes.sizeof(ctypes.c_int)])
        count *= 2


def darwin_family(pid):
    group, parent = 2, 6
    family = darwin_pids(group, pid)
    if pid not in family:
        raise ProcessLookupError(pid)
    pending = list(family)
    while pending:
        fresh = darwin_pids(parent, pending.pop()) - family
        pending.extend(fresh)
        family.update(fresh)
    sizes = {}
    info = (ctypes.c_uint64 * 64)()
    for p in family:
        if guard["LIBC"].proc_pid_rusage(p, 2, ctypes.byref(info)) != 0:
            raise ProcessLookupError(p)
        sizes[p] = info[8] // 1024
    return sizes


def table_kib(pid):
    return group_kib(pid, guard["process_table"]())


def resident_kib(pid, methods=None):
    if sys.platform == "darwin" and guard["LIBC"] is not None:
        for attempt in range(2):
            try:
                sizes = darwin_family(pid)
            except ProcessLookupError as exc:
                if attempt == 0 and exc.args != (pid,):
                    if methods is not None:
                        methods["retry"] += 1
                    continue
                break
            except (OSError, AttributeError):
                break
            if methods is not None:
                methods["direct"] += 1
            return sum(sizes.values())
    if methods is not None:
        methods["table"] += 1
    return table_kib(pid)


def measure(command, *, log, env, cwd, timeout=3600, interval=0.05, sampler=resident_kib):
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
                peak = max(peak, sampler(child.pid))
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
        observer = threading.Thread(target=watch, daemon=True)
        observer.start()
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
            observer.join()
    if errors:
        raise ValueError(f"{log}: {errors[0]}")
    rss = usage.ru_maxrss / (1024 if sys.platform == "darwin" else 1)
    return dict(status=child.returncode, wall_s=round(elapsed, 6),
                cpu_s=round(usage.ru_utime + usage.ru_stime, 6), user_s=round(usage.ru_utime, 6),
                system_s=round(usage.ru_stime, 6), samples=samples, sample_interval_s=interval,
                group_rss_mib=round(peak / 1024, 3), maxrss_mib=round(rss / 1024, 3),
                peak_mib=round(max(peak, rss) / 1024, 3), load=list(load))


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def cpu_share():
    raw = subprocess.check_output(["ps", "-A", "-o", "%cpu="], text=True, env=dict(os.environ, LC_ALL="C"))
    values = [float(line) for line in raw.split()]
    require(values and all(0 <= v < float("inf") for v in values), "missing CPU samples")
    return sum(values) / (100 * os.cpu_count())


class Idle:
    def __init__(self, seconds, probe=cpu_share, pause=time.sleep):
        require(type(seconds) is int and seconds >= 0, "invalid idle wait")
        self.seconds = seconds
        self.probe = probe
        self.pause = pause
        self.waited = 0
        self.groups = {}

    def before(self, name):
        if not self.seconds:
            return
        require(name not in self.groups, "duplicate load check")
        readings = self.groups[name] = []
        while True:
            readings.append(self.probe())
            if readings[-1] <= 0.25:
                return
            require(self.waited < self.seconds, f"CPU still busy before {name}, idle wait exhausted")
            if len(readings) == 1:
                print(f"Waiting for lower CPU activity before {name}", flush=True)
            self.pause(1)
            self.waited += 1

    def record(self, result):
        if self.seconds:
            result["idle"] = dict(limit=self.seconds, paused=self.waited, groups=self.groups)
        return result
