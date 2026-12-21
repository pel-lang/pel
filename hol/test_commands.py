import hashlib
import json
from pathlib import Path
import runpy
import tempfile
import unittest


def require(condition, message):
    if not condition:
        raise ValueError(message)


CHECK = runpy.run_path(str(Path(__file__).with_name("commandcheck.py")), init_globals={"require": require})
ROOT = Path(__file__).resolve().parents[1]


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def receipt_digest(receipt):
    return digest(json.dumps(receipt, indent=2) + "\n")


class ClauseTimes(unittest.TestCase):
    def test_finished_attempts_include_failures_and_keep_their_locations(self):
        summary = runpy.run_path(str(ROOT / "hol/systems.py"))["clause_times"]
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "proof.tsv"
            self.assertEqual(summary(path), "")
            path.write_text("1.20\t2\t1\tok\n4.00\t1\t3\tno\n0.1\t2")
            report = summary(path)
            self.assertIn("2 completed clause attempts (5.20s summed)", report)
            self.assertIn("1/3 4.00s no, 2/1 1.20s ok", report)


class ModelReview(unittest.TestCase):
    def setUp(self):
        trial = runpy.run_path(str(ROOT / "hol/trial.py"))
        self.check = trial["check_review"]
        self.old = dict(model_sha256="old", definitions_sha256="a", contract_sha256="same")
        self.new = dict(self.old, model_sha256="new", definitions_sha256="b")
        self.review = dict(policy_sha256=receipt_digest(self.new), previous_definitions_sha256="a")
        self.reviews = dict(model_sha256="new", previous_model_sha256="old",
                            cases={"sample": self.review, "changed/sample": dict(self.review, policy_sha256="other")})

    def verify(self, policy, version=""):
        self.check(json.dumps(policy, indent=2).encode() + b"\n", "sample", version, receipt_digest(self.old), self.reviews)

    def test_implementation_change_keeps_the_same_review(self):
        self.verify(self.new)
        self.verify(self.new, "alternate")
        with self.assertRaisesRegex(ValueError, "reviewed command model"):
            self.verify(self.new, "changed")

    def test_source_review_cannot_be_downgraded(self):
        with self.assertRaisesRegex(ValueError, "reviewed command model"):
            self.verify(self.old)
        self.reviews = None
        self.verify(self.old)
        with self.assertRaisesRegex(ValueError, "original reviewed"):
            self.verify(self.new)

    def test_even_a_new_digest_must_preserve_the_contract(self):
        changed = dict(self.new, contract_sha256="different")
        self.review["policy_sha256"] = receipt_digest(changed)
        with self.assertRaisesRegex(ValueError, "beyond the model"):
            self.verify(changed)

    def test_each_contract_has_a_distinct_model_review(self):
        trial = runpy.run_path(str(ROOT / "hol/trial.py"))
        names = json.loads((trial["TRIAL"] / "trial.lock").read_bytes())["cases"]
        reviews = trial["model_reviews"](names)
        for name in names:
            self.assertNotEqual(reviews["cases"][name]["policy_sha256"],
                                reviews["cases"]["changed/" + name]["policy_sha256"])


class Streams(unittest.TestCase):
    def setUp(self):
        language = runpy.run_path(str(ROOT / "hol/language.py"), init_globals={"require": require})
        self.streams = language["STREAMS"]
        self.cases = language["stream_cases"]
        self.verify = runpy.run_path(str(ROOT / "hol/release.py"))["stream_results"]

    def test_producer_samples_belong_to_the_verified_images(self):
        images = {key: name + ".elf" for key, (name, _) in self.streams.items()}
        cases = self.cases(images)
        self.assertEqual(len(self.streams), 12)
        self.assertEqual(len(cases), 705)
        samples = {name: image for name, image, *_ in cases}
        for key, (name, suffix) in self.streams.items():
            self.assertEqual(samples[name + "-" + suffix], images[key])

    def test_every_stream_has_its_own_producer_receipt(self):
        readers, builds = {}, {}
        for key, (name, _) in self.streams.items():
            receipt = dict(verified=True, target="pel-linux-arm64-stream-2", elf_sha256=digest(name),
                           inference_steps=1, checked_theorems=["program_contract", "program_sized",
                           "program_traces", "linux_made", "linux_sized", "pel_main_unique", "pel_main_unique_out"])
            readers[key] = receipt
            builds[name + ".linux"] = dict(receipt_sha256=receipt_digest(receipt))
        system = dict(readers=readers, linux_builds=builds, linux_services=list(readers.values()))
        self.verify(system)
        receipt = readers["frame"]
        image = builds["readframe.linux"]
        for wrong in ("pel-linux-arm64-stream-1", "pel-linux-arm64-command-1"):
            receipt["target"] = wrong
            image["receipt_sha256"] = receipt_digest(receipt)
            with self.assertRaisesRegex(SystemExit, "stream verification"):
                self.verify(system)
        receipt["target"] = "pel-linux-arm64-stream-2"
        image["receipt_sha256"] = receipt_digest(receipt)
        self.verify(system)
        for image in list(builds):
            original = builds.pop(image)
            with self.assertRaisesRegex(SystemExit, "stream verification"):
                self.verify(system)
            builds[image] = dict(receipt_sha256="0" * 64)
            with self.assertRaisesRegex(SystemExit, "stream verification"):
                self.verify(system)
            builds[image] = original


class Commands(unittest.TestCase):
    def setUp(self):
        samples = CHECK["SAMPLES"]
        labels = [row[0] for row in CHECK["utility_cases"](None, None, None, None)]
        receipts = {}
        artifacts = {}
        self.tools = {tool: digest(tool) for tool in ("pel", "pel-prover", "pel-check", "pel-verify")}
        builds = {}
        logs = []
        for name in samples:
            receipt = dict(verified=True, target=CHECK["TARGET"], proofs=10, shared_model_proofs=0,
                           stack_bytes=16, checked_theorems=sorted(CHECK["CLAIMS"]), inference_steps=100,
                           elf_sha256=digest(name), policy_sha256=digest(name + ".policy"))
            receipts[name] = receipt
            artifacts[name] = dict(sources=CHECK["sources"](ROOT / "examples" / name), bundle=digest(name + ".pack"),
                                   elf=digest(name), policy=digest(name + ".policy"))
            builds[name + ".linux"] = dict(build_ms=1, rebuild_ms=1, receipt_sha256=receipt_digest(receipt))
            logs.append(f"PEL LINUX PRODUCED {name}.linux 1 1 " + builds[name + ".linux"]["receipt_sha256"])
        logs.append(f"PEL LINUX PRODUCERS {len(builds)}")
        totals = "30 traces, 300 inferences, 4096 bytes"
        replay = f"checked: {totals} by check.go; {totals} by check.py; unchecked: 0"
        self.data = dict(receipts=receipts, executions=len(labels), independent=replay, shared_proofs=[0, 4, 4, 4],
                         artifacts=artifacts, tools=dict(self.tools), model_archive=digest("model"),
                         resources=sorted(CHECK["RESOURCES"]), translations={n: 1 for n in samples},
                         delivery="missing unrelated status-absent status-unrelated header argv start body target model contract program_traces program_status".split())
        self.system = dict(linux=labels, utilities=self.data, linux_builds=builds, linux_services=list(receipts.values()))
        self.logs = "\n".join(logs)

    def check(self):
        return CHECK["release_utilities"](self.system, self.logs, ROOT, self.tools)

    def test_complete_release(self):
        self.assertGreaterEqual(self.check(), 46)

    def test_both_checkers_must_match(self):
        original = self.data["independent"]
        for field, replacement in [("30 traces", "29 traces"), ("4096 bytes", "4097 bytes"),
                                   ("300 inferences", "301 inferences"), ("unchecked: 0", "unchecked: 1")]:
            self.data["independent"] = original.replace(field, replacement, 1)
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.check()

    def test_required_failures(self):
        for field in ("resources", "delivery"):
            removed = self.data[field].pop()
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.check()
            self.data[field].append(removed)

    def test_require_exactly_one_execution(self):
        self.system["linux"].remove("filecopy-quota-prefix")
        with self.assertRaises(ValueError):
            self.check()
        self.system["linux"].extend(["filecopy-quota-prefix"] * 2)
        with self.assertRaises(ValueError):
            self.check()

    def test_guest_rows_must_match_each_receipt_once(self):
        lines = self.logs.splitlines()
        first = lines[0]
        self.logs = "\r\n".join(reversed(lines))
        self.check()
        for row in (first[:-64] + "0" * 64, first.replace(" 1 1 ", " 2 1 "), first + " extra",
                    first + "\n" + first, "", lines[-1] + "\n" + first):
            self.logs = "\n".join([row, *lines[1:]])
            with self.subTest(row=row), self.assertRaisesRegex(ValueError, "Linux producer log"):
                self.check()

    def test_substituted_producer_receipt(self):
        builds = self.system["linux_builds"]
        builds["filecmp.linux"] = builds["filecopy.linux"]
        with self.assertRaises(ValueError):
            self.check()

    def test_changed_policy_with_matching_producer_receipt(self):
        receipt = self.data["receipts"]["echoarg"]
        build = self.system["linux_builds"]["echoarg.linux"]
        for policy in (None, digest("other.policy")):
            if policy is None:
                del receipt["policy_sha256"]
            else:
                receipt["policy_sha256"] = policy
            previous = build["receipt_sha256"]
            build["receipt_sha256"] = receipt_digest(receipt)
            self.logs = self.logs.replace(previous, build["receipt_sha256"])
            with self.subTest(policy=policy), self.assertRaisesRegex(ValueError, "source, policy or image"):
                self.check()

    def test_inputs_and_tools(self):
        inputs = self.data["artifacts"]["bytecount"]
        for table, key in [(inputs["sources"], "main.pel"), (inputs, "elf"), (self.data["tools"], "pel-check")]:
            original = table[key]
            table[key] = digest("other")
            with self.subTest(field=key), self.assertRaises(ValueError):
                self.check()
            table[key] = original

    def test_receiver_and_model_reuse(self):
        self.data["shared_proofs"] = [0, 4, 4, 0]
        with self.assertRaises(ValueError):
            self.check()
        self.data["shared_proofs"] = [0, 4, 4, 4]
        self.system["linux_services"].pop()
        with self.assertRaises(ValueError):
            self.check()


if __name__ == "__main__":
    unittest.main()
