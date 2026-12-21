import json
from pathlib import Path
import runpy
import unittest
from unittest.mock import Mock


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/mappedcheck.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class MappedHeap(unittest.TestCase):
    def test_region_report_preserves_verified_inputs(self):
        digest = "a" * 64
        regions = runpy.run_path(str(ROOT / "hol/regions.py"),
                                 init_globals={"require": CHECK["require"], "sha": lambda path: digest})
        host = Path("/work/regions/regions-c")
        link = dict(path=str(host), platform="linux-arm64", sha256=digest)
        receipt = dict(symbol="pel_regiontouch", linked=[link])
        data = (Path("regiontouch"), "bundle", "policy", None, ("verify",), dict(symbol=receipt["symbol"]))
        suite = Mock(crosscheck=True, regions=[])
        suite.run.return_value = json.dumps(receipt)
        report = regions["check_links"](suite, data, [host], "model")
        self.assertEqual(suite.regions, [("bundle", "policy", receipt, "model")])
        suite.reproduce.assert_called_once_with(data[0], False, "policy", receipt, host.name)
        self.assertEqual(report, dict(receipt, linked=[dict(link, path=host.name)]))
        self.assertEqual(report, regions["reported_receipt"](suite.regions[0][2]))
        for altered in (dict(link, path="/other/regions-c"), dict(link, sha256="b" * 64)):
            suite.run.return_value = json.dumps(dict(receipt, linked=[altered]))
            with self.assertRaisesRegex(ValueError, "link receipts disagree"):
                regions["check_links"](suite, data, [host], "model")
        self.assertEqual(len(suite.regions), 1)
        suite.reproduce.assert_called_once()

    def verify(self):
        return CHECK["release_mapped"](ROOT, self.data, self.data["receiver_log"])

    def test_word_regions(self):
        self.data = json.loads((ROOT / "experiments/devloop/mapped-m112.json").read_bytes())
        report = self.verify()
        self.assertEqual((report["apps"], report["rejections"]), (7, 14))
        bad = "0" * 64
        replace(self, self.data, {
            "mapped clients rs": bad,
            "mapped apps mapped sources main.pel": bad,
            "mapped apps mapped adapter": "050180d22108c59b",
            "mapped apps retireid proofs vocab_ledger": bad,
            "mapped apps mapped verification stack_bytes": 304,
            "mapped apps wordregion verification target": "pel-linux-arm64-region-1",
            "mapped apps wordregion object": bad,
            "mapped apps wordregion policy_sha256": bad,
            "mapped apps mapped linked 0 sha256": bad,
            "mapped apps heapmap proofs grow_pair__pel_u64_body": bad,
            "mapped apps dropmap proofs copy_within__pel_u64_body": bad,
            "mapped apps mapspan proofs span_count__pel_u64_body": "wrong",
            "mapped apps mapspan proofs copy_within__pel_u64_body": bad,
            "mapped apps unspan proofs grow_columns__pel_u64_body": bad,
            "mapped apps mapspan proofs set_column__pel_u64_body": bad,
            "mapped apps mapspan verification stack_bytes": 320,
            "mapped spans peak_padding_words": 0,
            "mapped spans metadata_bytes": 0,
            "mapped workload fragmented": 0,
            "linux_profiles mapped-c peak_kib": 0,
            "linux_regions 0 function_sha256": bad,
        }, self.verify)
        self.data["commands"] = [c for c in self.data["commands"] if c["name"] != "mapped reject address"]
        with self.assertRaises(ValueError):
            self.verify()


if __name__ == "__main__":
    unittest.main()
