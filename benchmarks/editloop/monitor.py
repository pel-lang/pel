import ctypes
import json
import os
from pathlib import Path
import queue
import runpy
import signal
import subprocess
import sys
import threading
import time


ROOT = Path(__file__).resolve().parents[2]
guard = runpy.run_path(str(ROOT / "hol/guard.py"))
libc = guard["LIBC"]


def frequency():
    if sys.platform == "linux":
        return 1.0 / os.sysconf("SC_CLK_TCK")
    if sys.platform == "darwin":
        timebase = (ctypes.c_uint32 * 2)()
        if libc is not None and libc.mach_timebase_info(ctypes.byref(timebase)) == 0 and all(timebase):
            return 1e-9 * timebase[0] / timebase[1]
    raise ValueError("process accounting requires Darwin or Linux")


TICK_S = frequency()


def mac_members(group):
    capacity = 32
    while True:
        pids = (ctypes.c_int * capacity)()
        size = ctypes.sizeof(pids)
        used = libc.proc_listpids(2, group, pids, size)
        if used < 0 or used % ctypes.sizeof(ctypes.c_int):
            raise ValueError(f"cannot sample editor process group {group}")
        if used < size:
            return set(pids[:used // ctypes.sizeof(ctypes.c_int)])
        capacity *= 2


def sample(pid):
    if sys.platform == "linux":
        fields = Path(f"/proc/{pid}/stat").read_bytes().rsplit(b")", 1)[1].split()
        return sum(map(int, fields[11:15])) * TICK_S, int(fields[21]) * (os.sysconf("SC_PAGE_SIZE") // 1024)
    info = (ctypes.c_uint64 * 64)()
    if libc.proc_pid_rusage(ctypes.c_int(pid), ctypes.c_int(2), ctypes.byref(info)) != 0:
        raise ProcessLookupError(f"missing process sample for {pid}")
    return sum(info[n] for n in (2, 3, 12, 13)) * TICK_S, info[8] // 1024


def members(root):
    if sys.platform == "darwin":
        return mac_members(root)
    return {p for p, _, group, _ in guard["process_table"]() if group == root}


def resident(root):
    if sys.platform == "linux":
        return sum(rss for _, _, group, rss in guard["process_table"]() if group == root)
    total = 0
    for p in mac_members(root):
        try:
            total += sample(p)[1]
        except ProcessLookupError:
            continue
    return total


def snapshot(root):
    until = time.monotonic() + .25
    delay = .001
    while True:
        group = members(root)
        if root in group:
            try:
                readings = [sample(p) for p in group]
            except (FileNotFoundError, ProcessLookupError):
                pass
            else:
                if group == members(root):
                    return sum(t for t, _ in readings), sum(rss for _, rss in readings)
        if time.monotonic() >= until:
            raise ValueError(f"unstable process group {root} at edit boundary: {sorted(group)}")
        time.sleep(delay)
        delay = min(.02, delay * 2)


class Session:
    def __init__(self, command, env, log, interval=.02, timeout=3600):
        self.command = command
        self.env = env
        self.log = log
        self.interval = interval
        self.timeout = timeout
        self.errors = []
        self.messages = queue.Queue()
        self.done = threading.Event()
        self.samples = []
        self.snapshot_peak = 0.
        self.number = 0
        self.total = 0.0
        self.idle_cpu = 0.0
        self.summary = {}

    def __enter__(self):
        self.started = time.monotonic()
        self.p = subprocess.Popen(self.command, env=self.env, cwd=ROOT, start_new_session=True,
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.reader = threading.Thread(target=self.read, daemon=True)
        self.watch = threading.Thread(target=self.monitor, daemon=True)
        self.reader.start()
        self.watch.start()
        return self

    def read(self):
        try:
            with self.log.open("wb") as out:
                for line in self.p.stdout:
                    stamp = time.monotonic()
                    out.write(line)
                    if line.startswith(b"pel-edit\t"):
                        out.flush()
                        self.messages.put((stamp, json.loads(line.split(b"\t", 1)[1])))
        except Exception as e:
            self.errors.append(str(e))
        finally:
            self.messages.put(None)

    def monitor(self):
        try:
            while not self.done.is_set():
                rss = resident(self.p.pid) / 1024
                self.samples.append((time.monotonic(), rss))
                if rss > guard["MEMORY"] or guard["free_gb"]() < guard["DISK"]:
                    raise ValueError("editor exceeded resource limit")
                self.done.wait(self.interval)
        except Exception as e:
            self.errors.append(str(e))
            self.stop()

    def stop(self):
        try:
            os.killpg(self.p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass

    def __exit__(self, exc_type, exc, tb):
        try:
            self.p.stdin.close()
        except BrokenPipeError:
            pass
        watchdog = threading.Timer(10 if exc_type is None else 2, self.stop)
        watchdog.start()
        try:
            _, status, usage = os.wait4(self.p.pid, 0)
            self.p.returncode = os.waitstatus_to_exitcode(status)
        finally:
            watchdog.cancel()
            self.done.set()
            self.reader.join(3)
            self.watch.join(3)
            self.p.stdout.close()
        gaps = [b[0] - a[0] for a, b in zip(self.samples, self.samples[1:])]
        self.summary.update(status=self.p.returncode, total_wall_s=round(time.monotonic() - self.started, 6),
                            total_cpu_s=round(usage.ru_utime + usage.ru_stime, 6),
                            peak_mib=round(max(self.snapshot_peak, max((rss for _, rss in self.samples), default=0)), 3),
                            interval_s=self.interval, samples=len(self.samples), cpu_tick_s=TICK_S,
                            cpu_boundary="request", last_snapshot_cpu_s=round(self.total, 6),
                            idle_cpu_s=round(self.idle_cpu, 6),
                            shutdown_cpu_s=round(usage.ru_utime + usage.ru_stime - self.total, 6),
                            max_sample_gap_s=round(max(gaps, default=0), 6))
        if exc_type is None and (self.p.returncode or self.errors or self.watch.is_alive() or self.reader.is_alive()):
            raise ValueError(f"editor failed, see {self.log}: {self.errors}")

    def request(self, name, on_generated=None, *, prepare=None, confirm=None):
        self.number += 1
        first = self.number == 1
        load = os.getloadavg()
        before = 0.0 if first else snapshot(self.p.pid)[0]
        if before + TICK_S < self.total:
            raise ValueError("editor CPU time regressed between requests")
        before = max(before, self.total)
        idle = before - self.total
        self.idle_cpu += idle
        start_index = 0 if first else len(self.samples)
        start = self.started if first else time.monotonic()
        payload = prepare() if prepare else name.encode() + b"\n"
        prepared = time.monotonic()
        self.p.stdin.write(payload)
        self.p.stdin.flush()
        events = {}
        while True:
            try:
                message = self.messages.get(timeout=max(.01, self.timeout - (time.monotonic() - start)))
            except queue.Empty as e:
                raise ValueError(f"no edit response, see {self.log}") from e
            if message is None:
                raise ValueError(f"editor stopped, see {self.log}: {self.errors}")
            stamp, data = message
            stage = data["stage"]
            if (data["id"], data["name"], data["linked"]) != (self.number, name, False) or stage in events:
                raise ValueError("stale or duplicate edit response")
            events[stage] = data | dict(latency_s=round(stamp - start, 6))
            if stage in {"checked", "rejected"}:
                break
            if stage != "generated":
                raise ValueError("unknown response stage")
            if on_generated is not None:
                on_generated()
        if confirm:
            confirm(events)
            finish = time.monotonic()
        total, kib = snapshot(self.p.pid)
        delta = total - before
        self.total = max(before, total)
        peaks = [rss for _, rss in self.samples[start_index:]]
        peak = max([kib / 1024, *peaks])
        self.snapshot_peak = max(self.snapshot_peak, peak)
        if delta < -TICK_S or peak <= 0:
            raise ValueError("invalid session measurement")
        metrics = dict(wall_s=events[stage]["latency_s"], cpu_s=round(max(0., delta), 6),
                       idle_cpu_s=round(idle, 6), peak_mib=round(peak, 3), samples=len(peaks), load=list(load))
        if confirm:
            metrics.update(prepare_s=round(prepared - start, 6), confirmed_s=round(finish - start, 6))
        return events, metrics
