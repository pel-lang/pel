import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/queuecheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class MappedQueue(unittest.TestCase):
    def test_report_omits_work_directory_without_changing_replay_inputs(self):
        host = dict(path="/work/queue/queue-c", platform="linux-arm64", sha256="a" * 64)
        other = dict(host, path="/other/queue-c")
        report = CHECK["WORDS"]["REGIONS"]["reported_links"]
        self.assertEqual(report([host]), [dict(host, path="queue-c")])
        self.assertEqual(report([host]), report([other]))
        self.assertEqual(host["path"], "/work/queue/queue-c")

    def setUp(self):
        self.data = json.loads((ROOT / "experiments/devloop/queue-m113.json").read_bytes())

    def verify(self):
        return CHECK["release_queue"](ROOT, self.data, self.data["receiver_log"])

    def test_workload_and_proofs(self):
        result = self.verify()
        self.assertEqual((result["apps"], result["rejections"]), (3, 9))
        stats = result["workload"]
        self.assertEqual(stats["steps"], stats["pushed"] + stats["popped"] + stats["empty"] + stats["rejected"])
        self.assertEqual(stats["pushed"], stats["remaining"] + stats["popped"])
        self.assertEqual(stats["peak"], 3 * 8192 - 4)
        self.assertGreater(min(stats.values()), 0)
        bad = "0" * 64
        replace(self, self.data, {
            "queue clients rs": bad,
            "queue apps mapqueue sources main.pel": bad,
            "queue apps mapqueue verification stack_bytes": 0,
            "queue apps mapqueue adapter": "050180d22108c59b",
            "queue apps mapqueue proofs ring_expand__pel_u64_body": "wrong",
            "queue apps mappoll proofs advance_index_body": bad,
            "queue apps mapoffer policy_sha256": bad,
            "queue apps mapoffer verification symbol": "pel_mappoll",
            "queue apps mapoffer object": bad,
            "queue apps mappoll linked 1 sha256": bad,
            "queue apps mappoll machine": bad,
            "queue workload rejected": 0,
            "linux_profiles queue-c peak_kib": 0,
            "linux_regions 0 function_sha256": bad,
        }, self.verify)
        self.data["commands"] = [row for row in self.data["commands"] if row["name"] != "queue reject prefix"]
        with self.assertRaises(ValueError):
            self.verify()

    def test_region_families_can_be_checked_together(self):
        mapped = json.loads((ROOT / "experiments/devloop/mapped-m112.json").read_bytes())
        self.data["mapped"] = mapped["mapped"]
        self.data["linux_profiles"].update(mapped["linux_profiles"])
        for key in ("linux_regions", "linux", "commands"):
            self.data[key].extend(mapped[key])
        self.data["receiver_log"] = "\n".join([self.data["receiver_log"], mapped["receiver_log"], "PEL LINUX REGIONS 10"])
        self.assertEqual(self.verify()["apps"], 3)
        self.assertEqual(CHECK["WORDS"]["release_mapped"](ROOT, self.data, self.data["receiver_log"])["apps"], 7)
        self.data["linux_regions"][0] = self.data["linux_regions"][-1]
        with self.assertRaises(ValueError):
            self.verify()


if __name__ == "__main__":
    unittest.main()
