import hashlib
import json
from pathlib import Path
import runpy
import shutil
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


class CommandRun(unittest.TestCase):
    def fixture(self, phase, samples, cases):
        labels = [row[0] for row in cases]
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
        self.data = dict(receipts=receipts, executions=len(labels), independent=replay, shared_proofs=[0] + [4] * (len(samples) - 1),
                         artifacts=artifacts, tools=dict(self.tools), model_archive=digest("model"),
                         translations={n: 1 for n in samples})
        self.system = dict(linux=labels, linux_builds=builds, linux_services=list(receipts.values()))
        self.system[phase] = self.data
        self.logs = "\n".join(logs)


class Endpoints(CommandRun):
    def test_a_library_edit_changes_both_applications_without_a_version_bump(self):
        with tempfile.TemporaryDirectory() as tmp:
            projects = Path(tmp)
            apps = ("recordpair", "recordfile")
            for name in (*apps, "recordio"):
                shutil.copytree(ROOT / "examples" / name, projects / name, ignore=shutil.ignore_patterns("build"))
            read = CHECK["application_inputs"]
            original = {name: read(projects / name) for name in apps}
            path = projects / "recordio/records.peli"
            path.write_bytes(path.read_bytes() + b"\n")
            for name in apps:
                before, after = original[name], read(projects / name)
                self.assertEqual(after[2], before[2])
                self.assertEqual(after[4]["recordio"]["version"], before[4]["recordio"]["version"])
                self.assertNotEqual(after[4]["recordio"]["sha256"], before[4]["recordio"]["sha256"])
                self.assertEqual({k for k in after[1] if after[1][k] != before[1][k]}, {"records.peli"})

    def setUp(self):
        self.cases = CHECK["endpoint_cases"](None, None, None, None)
        self.fixture("endpoints", CHECK["ENDPOINTS"], self.cases)
        self.logs += "\n" + "\n".join(CHECK["endpoint_log"](self.cases, True))
        self.data.update(relaxed=dict(elf=digest("writecursor"), policy=digest("relaxed")), refused=list(CHECK["REFUSALS"]))
        self.data.update(library=digest("recordio"), linked=[digest("host"), digest("guest")], applications={})
        self.system["linux"].append("recordio-client")
        self.system["linux_receivers"] = [dict(name="recordio", phase="endpoints", policy_sha256=self.data["library"],
                                              exports=1, linked=2, images=self.data["linked"].copy())]
        for name in ("recordpair", "recordfile"):
            _, _, manifest, _, packages = CHECK["application_inputs"](ROOT / "examples" / name)
            self.data["applications"][name] = dict(manifest=manifest, packages=packages,
                                                   elf=digest(name), policy=digest(name + ".policy"))
        errors = {k: v[-1] for k, v in CHECK["REFUSALS"].items()}
        errors["relaxed policy"] = "contract differs from policy"
        self.system["commands"] = [dict(name="refuse " + k, status=1, rejection=v, phase="endpoints") for k, v in errors.items()]

    def check(self):
        return CHECK["release_endpoints"](self.system, self.logs, ROOT, self.tools)

    def test_both_clients_and_producer_replays(self):
        self.assertEqual(self.check(), 52)
        self.assertEqual(self.logs.count("PEL ENDPOINTS pair-short-resume 0"), 2)
        self.assertIn("PEL ENDPOINTS pair-short-twice 1", self.logs)
        self.assertEqual(self.logs.count("PEL ENDPOINTS records-both 0"), 2)
        self.assertEqual(self.logs.count("PEL ENDPOINTS cursor-complete 0"), 2)
        for label in ["cursor-short", "records-right-shutdown", "dialog-left-invalid"]:
            self.assertIn("PEL ENDPOINTS " + label + " 1", self.logs)
        phase = next(row for row in self.cases if row[0] == "dialog-left-complete")
        second, a, b = phase[4][2]
        self.assertEqual((len(phase[2]), len(second[0])), (4096, 4096))
        self.assertEqual((len(phase[3]), len(second[1])), (63, 62))
        self.assertNotEqual(a[1], b[1])
        for name, first in (("staggered-left", 0), ("staggered-right", 1)):
            phase = next(row for row in self.cases if row[0] == name)
            parts = [(phase[2], phase[3]), *phase[4][2]]
            self.assertEqual(len(parts), 10)
            for step in range(4):
                active = first if step < 2 else 1 - first
                self.assertEqual(parts[2 * step + 1 - active], (b"", b""))
                self.assertTrue(all(parts[2 * step + active]))

    def test_package_and_linked_programs_are_required(self):
        self.system["linux_receivers"][0]["linked"] = 1
        with self.assertRaisesRegex(ValueError, "linked record library"):
            self.check()
        self.system["linux_receivers"][0]["linked"] = 2
        self.data["applications"]["recordfile"]["packages"]["recordio"]["sha256"] = digest("stale")
        with self.assertRaisesRegex(ValueError, "different command application"):
            self.check()

    def test_changed_or_duplicated_linked_image(self):
        receiver = self.system["linux_receivers"][0]
        receiver["images"][1] = digest("different")
        with self.assertRaisesRegex(ValueError, "linked record library"):
            self.check()
        receiver["images"][1] = self.data["linked"][1] = self.data["linked"][0]
        with self.assertRaisesRegex(ValueError, "linked record library"):
            self.check()

    def test_missing_rebuild_or_different_status(self):
        before = self.logs
        for old, new in [("records-both 0", ""), ("cursor-short 1", "cursor-short 0")]:
            self.logs = before.replace(old, new, 1)
            with self.assertRaisesRegex(ValueError, "endpoint log"):
                self.check()

    def test_must_change_only_the_contract(self):
        for key, value in [("elf", digest("other")), ("policy", digest("writecursor.policy"))]:
            original = self.data["relaxed"][key]
            self.data["relaxed"][key] = value
            with self.assertRaisesRegex(ValueError, "alternate contract"):
                self.check()
            self.data["relaxed"][key] = original

    def test_cannot_count_a_timeout_or_a_different_error(self):
        item = self.system["commands"][0]
        for key, value in [("status", 124), ("rejection", "unknown function"), ("phase", "utilities")]:
            original = item[key]
            item[key] = value
            with self.assertRaisesRegex(ValueError, "endpoint refusals"):
                self.check()
            item[key] = original


class Commands(CommandRun):
    def setUp(self):
        self.fixture("utilities", CHECK["SAMPLES"], CHECK["utility_cases"](None, None, None, None))
        self.data["resources"] = sorted(CHECK["RESOURCES"])
        self.data["delivery"] = ("missing unrelated status-absent status-unrelated header argv start body target "
                                 "model contract program_traces program_status").split()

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
