from copy import deepcopy
import ctypes
from pathlib import Path
import runpy
import sys
import unittest
from unittest.mock import patch


HERE = Path(__file__).resolve().parent
methods = runpy.run_path(str(HERE / "measure.py"))
resident = methods["resident_kib"]
actual = resident.__globals__


class Samplers(unittest.TestCase):
    def test_members(self):
        class Fake:
            def proc_listpids(self, kind, pid, buf, size):
                if kind == 2:
                    self.group = pid
                    self.capacity = len(buf)
                    result = list(range(21, 66))
                else:
                    result = {21: [22, 82], 22: [23, 82], 82: [83], 83: [84]}.get(pid, [])
                n = min(len(buf), len(result))
                buf[:n] = result[:n]
                return n * ctypes.sizeof(ctypes.c_int)

            def proc_pid_rusage(self, pid, version, info):
                buf = ctypes.cast(info, ctypes.POINTER(ctypes.c_uint64))
                buf[8] = pid * 1024
                return 0

        fake = Fake()
        with patch.dict(actual["guard"], LIBC=fake):
            sizes = methods["darwin_family"](21)
        self.assertEqual(fake.group, 21)
        self.assertGreater(fake.capacity, 45)
        self.assertEqual(sizes, {k: k for k in [*range(21, 66), 82, 83, 84]})

    def test_process_exit_retries_with_a_complete_table(self):
        def missing(pid):
            raise ProcessLookupError(pid)

        rows = [(20, 1, 20, 60), (19, 1, 20, 22), (25, 20, 25, 50), (28, 25, 25, 30), (29, 1, 1, 10)]
        with patch.dict(actual, darwin_family=missing), patch.dict(actual["guard"], LIBC=object(), process_table=lambda: rows):
            with patch.object(sys, "platform", "darwin"):
                self.assertEqual(resident(20), 162)
            with patch.object(sys, "platform", "linux"):
                self.assertEqual(resident(20), 162)

    def test_transient_child_refreshes_the_entire_family(self):
        from collections import Counter
        from unittest.mock import Mock

        probe = Mock(side_effect=[ProcessLookupError(22), {21: 15, 23: 25}])
        samples = Counter()
        with patch.dict(actual, darwin_family=probe), patch.object(sys, "platform", "darwin"):
            with patch.dict(actual["guard"], LIBC=object()):
                self.assertEqual(resident(21, samples), 40)
        self.assertEqual(probe.call_count, 2)
        self.assertEqual(samples, {"retry": 1, "direct": 1})

    def test_invalid_list_size(self):
        class Fake:
            def proc_listpids(self, *args):
                return 3

        with patch.dict(actual["guard"], LIBC=Fake()):
            with self.assertRaises(OSError):
                methods["darwin_family"](21)

    def test_absent_process_group_uses_table(self):
        rows = [(23, 1, 23, 4096), (29, 23, 29, 2048)]
        with patch.dict(actual, darwin_pids=lambda kind, root: set()), patch.object(sys, "platform", "darwin"):
            with patch.dict(actual["guard"], LIBC=object(), process_table=lambda: rows):
                self.assertEqual(resident(23), 6144)


class SamplingRecords(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        bench = runpy.run_path(str(HERE.parent / "benchmarks/verification/sampling.py"))
        cls.check = staticmethod(bench["validate"])
        shapes = {}
        lanes = ("table", "direct")
        for name, tree in bench["SHAPES"].items():
            n = bench["members"](tree)
            samples = [{lane: dict(wall_us=40 + i, cpu_us=20, rss_kib=[8192] * n)
                        for lane in (lanes if i % 2 == 0 else lanes[::-1])} for i in range(24)]
            shapes[name] = dict(trials=samples, members=n, summary=bench["summarize"](samples, lanes))
        cls.data = dict(schema="pel-sampling-1", passed=True, baseline=False, count=24, sources=bench["sources"](),
                        shapes=shapes, idle=dict(limit=30, paused=0, groups={k: [0.1] for k in shapes}))

    def test_retained_sampling(self):
        self.check(self.data, retained=True)

    def test_changes(self):
        for key, value in (
            ("count", 4),
            ("passed", False),
            ("sources", {}),
            ("shapes.single.summary.table.cpu_us", 0),
            ("shapes.nested.members", 4),
            ("shapes.nested.trials.0.direct.rss_kib", [2048]),
            ("shapes.children.trials.1.table.cpu_us", -30),
            ("shapes.children.trials.0.direct.rss_kib.0", 5),
            ("idle.groups.nested", [.95]),
        ):
            with self.subTest(key=key), self.assertRaises(ValueError):
                item = deepcopy(self.data)
                here = item
                parts = key.split(".")
                for k in parts[:-1]:
                    here = here[int(k) if k.isdigit() else k]
                k = parts[-1]
                here[int(k) if k.isdigit() else k] = value
                self.check(item, retained=True)


if __name__ == "__main__":
    unittest.main()
