import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import sys
import tarfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
measure = runpy.run_path(str(HERE / "measure.py"))["measure"]
workspace = runpy.run_path(str(HERE / "benchwork.py"))["workspace"]
PY = (sys.executable, "-I", "-B")
STAGES = {"proofs", "milestones", "systems", "budget", "devloop", "cachecheck", "demo", "scale",
          "install", "manifest", "linux-install", "linux-manifest", "relocated", "restored-manifest"}
RECEIVER = "pel-linux-arm64-split-1"
ROLES = ("previous", "candidate")
REVIEW = "migration needs an explicit review of the previous approval"
SCOPES = {"# pel approve: main and every trust fn": "main-and-trusted", "# pel approve: every function": "all"}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def relative(name):
    path = Path(name)
    require(name and path.parts and str(path) == name and not path.is_absolute() and ".." not in path.parts,
            f"expected a relative file path in manifest, got {name!r}")
    return path


def manifest(text):
    items = {}
    for line in text.splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        require(match and match[2] not in items, "malformed or duplicate checksum entry")
        relative(match[2])
        items[match[2]] = match[1]
    require(items, "empty checksum list")
    return items


def check_file(root, name, digest):
    path = root / relative(name)
    require(path.is_file() and path.resolve() == path and sha(path) == digest, f"unexpected contents of {path}")
    return path


def contents(root, hashes):
    files = {}
    for name, digest in hashes.items():
        files[name] = check_file(root, name, digest)
    return files


def inspect_release(root, pin):
    listing = check_file(root, "SHA256SUMS", pin)
    hashes = manifest(listing.read_text())
    files = contents(root, hashes)
    report = json.loads(files["result.json"].read_bytes())
    require(report["passed"] is True and STAGES <= report["seconds"].keys()
            and hashes["source.sha256"] == report["source_sha256"], "expected a successful full local release")
    facts = dict(manifest_sha256=pin, sources=report["source_sha256"], retained_files=len(hashes))
    for name, key in (("macos", "archive_sha256"), ("linux", "linux_archive_sha256")):
        archive = f"pel-tools-{name}-arm64.tar.gz"
        require(hashes[archive] == report[key], f"{name} distribution differs from the tested release")
        facts[key] = hashes[archive]
    return files, hashes, facts


def unpack(files, hashes, platform, work):
    prefix = "pel-tools" + ("-linux-arm64" if platform == "linux" else "")
    out = work / prefix
    known = {name: digest for name, digest in hashes.items() if name.startswith(prefix + "/")}
    with tarfile.open(files[f"pel-tools-{platform}-arm64.tar.gz"]) as stream:
        unpacked = set()
        for item in stream:
            name = relative(item.name)
            require(name.parts[0] == prefix and (item.isdir() or item.isfile() and item.name in known)
                    and item.name not in unpacked, "unexpected installation entry")
            unpacked.add(item.name)
            stream.extract(item, work, filter="data")
    contents(work, known)
    internal = manifest((out / "SHA256SUMS").read_text())
    require({prefix + "/" + n: h for n, h in internal.items()} == {n: h for n, h in known.items()
            if n != prefix + "/SHA256SUMS"}, "installation files differ from their manifest")
    return out


def project_inputs(listing):
    files = manifest(listing.read_text())
    chosen = sorted(k.removesuffix("/approved.lock") for k in files if re.fullmatch(r"examples/[^/]+/approved\.lock", k))
    require(chosen, "no retained approvals in the previous source manifest")
    result = {}
    for base in chosen:
        name = base.split("/")[1]
        entry = {p[len(base) + 1:]: value for p, value in files.items() if p.startswith(base + "/")}
        require({"approved.lock", "approved.text", "main.pel"} <= entry.keys()
                and all(relative(p).parts[0] != "build" for p in entry), "incomplete or dirty project")
        result[name] = entry
    return result


def project_files(source, listing):
    result = project_inputs(listing)
    for name, entry in result.items():
        contents(source / "examples" / name, entry)
    return result


def approved(lock, text):
    lines = lock.decode().split("\n")
    blocks = text.decode().split("\n\n")
    require(lines[0] in ("# pel approve: main and every trust fn", "# pel approve: every function")
            and not lines[-1] and not blocks[-1] and len(lines) == len(blocks) + 1, "invalid approval records")
    facts = {}
    for line, block in zip(lines[1:-1], blocks[:-1]):
        pair = re.fullmatch(r"(\S+) ([0-9a-f]{64})", line)
        header, _, body = block.partition("\n")
        require(pair and pair[1] not in facts and header == line and body and "\n" not in body
                and hashlib.sha256(body.encode()).hexdigest() == pair[2], "inconsistent approval records")
        facts[pair[1]] = body
    return lines[0], facts


def step_bound(name, statement):
    match = re.match(r"steps <= ([1-9][0-9]{0,19}) ", statement)
    require(match, "expected a constant instruction bound")
    n = int(match[1])
    base = "pel_" + name
    expected = (rf"steps <= {n} ({base}_steps: !f q n. installed {base}_code f q /\ q + {base}_size < WORD ==> "
                rf"meets_in (\r. {n}) f q n {base}_writes {base}_spec)")
    require(n < 1 << 64 and statement == expected, "step theorem changed outside its bound")
    return n


def tighter_steps(previous, candidate):
    old_scope, old = approved(*previous)
    new_scope, new = approved(*candidate)
    require(old_scope == new_scope and list(old) == list(new), "approval scope or entries changed")
    changes = {}
    for key, value in old.items():
        if value == new[key]:
            continue
        match = re.fullmatch(r"([A-Za-z_][A-Za-z_0-9]*)\.proved\.steps", key)
        require(match, "migration changed another approval")
        earlier = step_bound(match[1], value)
        later = step_bound(match[1], new[key])
        require(later < earlier, "no strict improvement in the step bound")
        changes[key] = dict(previous=earlier, candidate=later)
    require(changes, "expected changes to the approved step bounds")
    return changes


def candidate_inputs(project, source, inputs):
    keys = ("approved.lock", "approved.text")
    new = {name: sha(project / name) for name in keys}
    updated = inputs | new
    contents(project, updated)
    if updated == inputs:
        return inputs, {}
    old = tuple(check_file(source, name, inputs[name]).read_bytes() for name in keys)
    replacement = tuple(check_file(project, name, new[name]).read_bytes() for name in keys)
    changes = tighter_steps(old, replacement)
    previous = {name: inputs[name] for name in keys}
    return updated, dict(previous=previous, candidate=new, changes=changes)


def step_comparison(previous, candidate):
    require(previous.keys() <= candidate.keys(), "candidate dropped a tighter step bound")
    result = {}
    for name, proposal in candidate.items():
        prior = previous.get(name, {})
        earlier = prior.get("changes", {})
        changes = proposal["changes"]
        require(prior.get("previous", proposal["previous"]) == proposal["previous"]
                and earlier.keys() <= changes.keys(), "step comparisons need the same original approvals")
        bounds = {}
        for key, new in changes.items():
            old = earlier.get(key, dict.fromkeys(("previous", "candidate"), new["previous"]))
            require(old["previous"] == new["previous"] and new["candidate"] <= old["candidate"],
                    "candidate relaxed a step bound or used another starting point")
            bounds[key] = dict(previous=old["candidate"], candidate=new["candidate"])
        result[name] = dict(changes=bounds)
    return result


def review(raw, lock):
    data = json.loads(raw)
    require(data["schema"] == "pel-review-1" and data["previous_mode"] == data["mode"]
            and data["previous_lock_sha256"] == data["proposed_lock_sha256"] == lock
            and data["changes"] == 0 and data["items"] and all(row["change"] == "same" for row in data["items"]),
            REVIEW)
    return dict(mode=data["mode"], changes=data["changes"], items=len(data["items"]),
                missing=data["missing_facts"], assumptions=data["assumptions"])


def unbounded(text):
    require(isinstance(text, str) and re.fullmatch(r"unbounded \([^\n]+\)", text), REVIEW)
    return text


def text_sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def reasons(data, lock, stored):
    scope, facts = approved(*stored)
    rows = data["items"]
    require(data["schema"] == "pel-review-1" and hashlib.sha256(stored[0]).hexdigest() == lock
            and data["previous_lock_sha256"] == lock and data["mode"] == data["previous_mode"] == SCOPES[scope]
            and [row["key"] for row in rows] == list(facts), REVIEW)
    lines, changes = [scope], {}
    for row in rows:
        key, text, old = row["key"], row["text"], facts[row["key"]]
        require(isinstance(text, str) and row["sha256"] == text_sha(text), REVIEW)
        lines.append(key + " " + row["sha256"])
        if row["change"] == "same":
            require(text == old and row["previous"] is None, REVIEW)
            continue
        require(row["change"] == "changed" and row["kind"] == "fact" and row["previous"] == old != text
                and re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*\.proved\.(steps|stack)", key), REVIEW)
        changes[key] = dict(previous=unbounded(old), candidate=unbounded(text), previous_sha256=text_sha(old),
                            candidate_sha256=row["sha256"])
    proposed = text_sha("\n".join(lines) + "\n")
    require(changes and data["changes"] == len(changes) and data["proposed_lock_sha256"] == proposed != lock, REVIEW)
    return dict(mode=data["mode"], changes=data["changes"], items=len(rows), missing=data["missing_facts"],
                assumptions=data["assumptions"]), changes


def reviewed(raw, lock, stored=None):
    data = json.loads(raw)
    if stored is None or all(row["change"] == "same" for row in data["items"]):
        return review(raw, lock), {}
    return reasons(data, lock, stored)


def report(raw, approval, lock, updates=()):
    data = json.loads(raw)
    events = data["shape"] in ("events", "stream")
    theorem = "program_contract" if events else "program_machine_code"
    require(data["schema"] == "pel-report-1" and data["lock_sha256"] == lock and data["approval"] == approval["mode"]
            and data["contract_theorem"] == theorem and data["linked_bytes"] > 0 and not data["assumptions"]
            and sorted(data["updated_facts"]) == sorted(updates), "build changed its approved statement or proof facts")
    if "main.proved.steps" in updates:
        require(data["steps_bound"] == str(updates["main.proved.steps"]["candidate"]), "different main step bound")
    return {k: data[k] for k in ("approval", "contract_theorem", "lock_sha256", "assumptions", "shape", "linked_bytes",
                                 "exact", "stack_bytes", "steps_bound", "updated_facts", "given", "targets")}


def expected_outputs(data, program):
    outputs = {n: program[n] for n in ("program.bin", "program.holproof")}
    targets = {}
    for item in data["targets"]:
        path, target = item["file"], item["target"]
        require(len(relative(path).parts) == 1 and path not in outputs and target not in targets, "duplicate output")
        outputs[path] = item["sha256"]
        targets[target] = item["entry_theorem"]
    if data["shape"] in ("events", "stream"):
        name = "linux-arm64-stream" if data["shape"] == "stream" else "linux-arm64"
        require(targets == {name: "program_traces"}, "expected the Linux event trace proof")
    else:
        require({"macos-arm64", "linux-arm64"} <= targets.keys(), "missing macOS or Linux image")
    return outputs


def artifacts(build, data):
    outputs = expected_outputs(data, {n: sha(build / n) for n in ("program.bin", "program.holproof")})
    code = (build / "program.bin").read_bytes()
    require(len(code) == data["linked_bytes"], "incorrect image length")
    for item in data["targets"]:
        file = check_file(build, item["file"], item["sha256"])
        require(code in file.read_bytes(), "target does not carry the linked program")
    return outputs


def profile(trace, reused):
    proof = [s.split("\t") for s in trace.read_text().splitlines() if s.startswith("run\t")]
    require(proof and all(len(v) == 5 and v[-1] in ("proved", "unchanged", "kept", "shared") for v in proof),
            "missing or malformed build profile")
    hits = sum(v[-1] != "proved" for v in proof)
    require(not reused or hits == len(proof), "rebuild needed a new proof search")
    return dict(requests=len(proof), hits=hits)


def replay(text):
    match = re.fullmatch(r"checked: ([1-9]\d*) traces, ([1-9]\d*) inferences, ([1-9]\d*) bytes by check.go; "
                         r"\1 traces, \2 inferences, \3 bytes by check.py; unchecked: 0", text.strip().splitlines()[-1])
    require(match, "expected complete independent replay by both checkers")
    return dict(zip(("traces", "inferences", "bytes"), map(int, match.groups())))


def receipt(policy, pack, image, data):
    spec = json.loads(policy.read_bytes())
    require(data["verified"] is True and data["target"] == spec["format"] == RECEIVER
            and sha(policy) == data["policy_sha256"] and sha(image) == data["elf_sha256"]
            and data["proofs"] > 0 and data["inference_steps"] > 0
            and data["stack_bytes"] <= spec["stack_bytes"]
            and sorted(data["checked_theorems"]) == sorted(spec["theorem_sha256"])
            and {"program_start", "program_machine_code", "program_step_limit", "program_traces"}
            <= set(data["checked_theorems"]), "incomplete or different receiver decision")
    return dict(data, pack_sha256=sha(pack), model_sha256=spec["model_sha256"])


def withdrawal(deliveries, decisions, checkers, withdrawn):
    actions = {}
    for name, artifact in deliveries.items():
        blocked = any(artifact[field] in withdrawn for field in ("model_sha256", "policy_sha256", "pack_sha256", "elf_sha256"))
        eligible = []
        if not blocked:
            for checker, identifier in checkers.items():
                if identifier not in withdrawn and decisions.get(checker, {}).get(name) == artifact:
                    eligible.append(checker)
        actions[name] = sorted(eligible)
    return actions


class Trial:
    def __init__(self, args, root, result):
        self.root, self.args, self.result = root, args, result
        self.files = {}
        self.kits = {}
        self.env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
        self.times = result["measurements"] = {}

    def run(self, key, *command, settings=None, receiver=False, accepted=True):
        require(key not in self.times, f"duplicate stage {key}")
        env = dict(PATH="/nonexistent", TMPDIR=str(self.root)) if receiver else self.env | (settings or {})
        log = self.root / (key + ".log")
        row = self.times[key] = measure(command, cwd=self.root, env=env, log=log, interval=.1)
        require(row["status"] == 0 if accepted else row["status"] > 0, f"unexpected exit status, see {log.name}")
        print(f"{key} {row['wall_s']:.3f}s CPU {row['cpu_s']:.3f}s peak {row['peak_mib']:.1f} MiB", flush=True)
        return log.read_text()

    def prepare(self):
        releases = self.result["releases"] = {}
        deliveries = self.result["deliveries"] = {}
        for role in ROLES:
            files, hashes, facts = inspect_release(getattr(self.args, role), getattr(self.args, role + "_sha256"))
            releases[role] = facts
            self.files[role] = files
            directory = self.root / role
            directory.mkdir()
            kit = self.kits[role] = unpack(files, hashes, "macos", directory)
            guest = unpack(files, hashes, "linux", directory)
            facts["tools"] = {n: sha(kit / "bin" / n) for n in ("pel", "pel-prover", "pel-check", "pel-verify")}
            facts["linux_verifier"] = sha(guest / "bin/pel-verify")
            require(facts["linux_verifier"] == sha(kit / "share/pel/linux-arm64/pel-verify"),
                    "Linux receivers differ across archives")
            deliveries[role] = receipt(files["demo/reviewed.json"], files["demo/candidate.pack"], files["demo/checked.elf"],
                                       json.loads(files["demo/verification.json"].read_bytes()))
        require(releases["previous"]["manifest_sha256"] != releases["candidate"]["manifest_sha256"],
                "expected two separate releases")
        require(deliveries["previous"]["policy_sha256"] == deliveries["candidate"]["policy_sha256"],
                "the candidate uses a different policy, a separate review is required")
        self.projects = self.result["inputs"] = project_files(self.args.source, self.files["previous"]["source.sha256"])
        self.policy = self.root / "retained.json"
        shutil.copyfile(self.files["previous"]["demo/reviewed.json"], self.policy)

    def compare(self):
        expected = self.result["deliveries"]
        decisions = self.result["receivers"] = {}
        for role in ROLES:
            receiver = self.kits[role] / "bin/pel-verify"
            checks = decisions[role] = {}
            for label in ROLES:
                key = f"verify-{role}-{label}"
                pack = self.files[label]["demo/candidate.pack"]
                dest = self.root / (key + ".elf")
                text = self.run(key, receiver, pack, "--policy", self.policy, "--extract", dest, "--json", receiver=True)
                checks[label] = receipt(self.policy, pack, dest, json.loads(text))
                require(checks[label] == expected[label], f"different result for {label} with {role} verifier")
            invalid = self.root / (role + "-different.json")
            raw = self.policy.read_bytes()
            before = expected["previous"]["model_sha256"].encode()
            require(raw.count(before) == 1 and before != b"0" * 64, "expected a single reviewed model")
            invalid.write_bytes(raw.replace(before, b"0" * 64))
            dest = invalid.with_suffix(".elf")
            text = self.run(f"reject-{role}", receiver, self.files["previous"]["demo/candidate.pack"], "--policy", invalid,
                            "--extract", dest, "--json", receiver=True, accepted=False)
            bad = json.loads(text)
            require(not dest.exists() and bad["verified"] is False and bad["error"] == "machine model differs from policy",
                    "expected rejection of the unapproved machine model before extraction")
            self.result.setdefault("refused", {})[role] = bad["error"]
        ids = {role: data["tools"]["pel-verify"] for role, data in self.result["releases"].items()}
        outcomes = self.result["withdrawal"] = {}
        for field, identifier in dict(verifier=ids["previous"], model=expected["previous"]["model_sha256"],
                                      policy=expected["previous"]["policy_sha256"]).items():
            outcome = outcomes[field] = withdrawal(expected, decisions, ids, {identifier})
            allowed = ["candidate"] if field == "verifier" and ids["candidate"] != ids["previous"] else []
            require(all(v == allowed for v in outcome.values()), f"wrong withdrawal result for {field}")
        if self.args.kernel:
            self.result["kernel_sha256"] = sha(self.args.kernel)
            linux = self.result["linux"] = {}
            for role, label in (("candidate", "previous"), ("previous", "candidate")):
                receiver = self.root / role / "pel-tools-linux-arm64/bin/pel-verify"
                key = "linux-" + role + "-" + label
                text = self.run(key, *PY, HERE / "linux.py", "--kernel", self.args.kernel, "--receiver", receiver,
                                self.files[label]["demo/candidate.pack"], self.policy)
                require(expected[label]["elf_sha256"] in text and "PEL LINUX PASS 8" in text,
                        f"Linux receiver did not run the retained program in {key}")
                linux[role] = dict(delivery=label, cases=8, sha256=expected[label]["elf_sha256"])

    def migration(self, phase):
        role = "previous" if phase == "rollback" else phase
        kit = self.kits[role]
        pel = kit / "bin/pel"
        base = self.root / role
        env = dict(PEL_APPROVED="1", PEL_CACHE=str(base / "cache"), PEL_JOBS=str(self.args.jobs))
        restored = phase == "rollback"
        checks = self.result.setdefault("projects", {})[phase] = {}
        dirs = []
        for name, inputs in self.projects.items():
            project = base / "projects" / name
            key = phase + "-" + name + "-"
            build = project / "build"
            if restored:
                first = self.result.get("previous_steps", {}).get(name)
                if first:
                    inputs = inputs | first["candidate"]
            else:
                project.mkdir(parents=True)
                for file in inputs:
                    dest = project / file
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(self.args.source / "examples" / name / file, dest)
            contents(project, inputs)
            lock = inputs["approved.lock"]
            before = review(self.run(key + "review", pel, "review", project, "--json", settings=env), lock)
            row = checks[name] = dict(before=before)
            steps = ("return",) if restored else ("fresh", "repeat")
            for step in steps:
                trace = self.root / (key + step + ".tsv")
                settings = dict(env, PEL_PROFILE=str(trace))
                if step != "fresh":
                    settings["PEL_NO_SEARCH"] = "1"
                self.run(key + step, pel, "build", project, settings=settings)
                updates = {}
                if step == "fresh" and (self.args.inspect_previous_steps or self.args.inspect_tighter_steps and phase == "candidate"):
                    inputs, proposal = candidate_inputs(project, self.args.source / "examples" / name, inputs)
                    if proposal:
                        group = "proposed_steps" if phase == "candidate" else "previous_steps"
                        self.result.setdefault(group, {})[name] = proposal
                        updates = proposal["changes"]
                        lock = inputs["approved.lock"]
                contents(project, inputs)
                raw = self.run(key + step + "-report", pel, "report", project, "--json", settings=env)
                data = report(raw, before, lock, updates)
                images = artifacts(build, data)
                row[step] = profile(trace, step != "fresh")
                if step == "fresh":
                    row.update(report=data, artifacts=images)
                else:
                    original = self.result["projects"][role][name]
                    expected = dict(original["report"], updated_facts=[])
                    require(data == expected and images == original["artifacts"],
                            f"rebuild changed the artifacts of {name}")
            stored = None
            if self.args.inspect_unbounded_reasons and phase == "candidate":
                contents(project, inputs)
                stored = tuple((project / n).read_bytes() for n in ("approved.lock", "approved.text"))
            raw = self.run(key + "reviewed", pel, "review", project, "--json", settings=env)
            after, changed = reviewed(raw, lock, stored)
            row["after"] = after
            contents(project, inputs)
            if changed:
                self.result.setdefault("changed_reasons", {})[name] = changed
            require(not after["missing"] and after["assumptions"] == before["assumptions"], "incomplete post-build review")
            dirs.append(build)
        if not restored:
            summary = self.run(phase + "-replay", *PY, kit / "share/pel/hol/checkall.py", "--go", kit / "bin/pel-check",
                               "--py", "all", "--jobs", str(self.args.jobs), "--log", base / "replay", *dirs)
            self.result.setdefault("replay", {})[phase] = replay(summary)

    def inspect_steps(self):
        changes = step_comparison(self.result.get("previous_steps", {}), self.result.get("proposed_steps", {}))
        self.result["review_required"] = bool(changes or self.result.get("changed_reasons"))
        if not changes:
            return
        reader = HERE / "stepread.py"
        records = self.result["step_evidence"] = dict(reader_sha256=sha(reader))
        for role in ROLES:
            requests = {}
            for name, review in changes.items():
                evidence = self.result["projects"][role][name]["artifacts"]
                requests[name] = dict(build=str(self.root / role / "projects" / name / "build"),
                                      proof=evidence["program.holproof"], image=evidence["program.bin"],
                                      bounds={k.removesuffix(".proved.steps"): v[role]
                                              for k, v in review["changes"].items()})
            path = self.root / (role + "-steps.json")
            path.write_text(json.dumps(requests))
            hol = self.kits[role] / "share/pel/hol"
            data = json.loads(self.run(role + "-steps", *PY, reader, path, "--hol", hol))
            require(data["projects"].keys() == changes.keys() and data["inferences"] > 0 and data["traces"] > 0,
                    "missing step inspection")
            for name, item in data["projects"].items():
                require({k: row["bound"] for k, row in item.items()} == requests[name]["bounds"],
                        "step evidence does not match review")
            data["checker_sha256"] = sha(hol / "check.py")
            records[role] = data
        require(sha(reader) == records["reader_sha256"], "step reader changed")

    def check(self):
        self.prepare()
        self.compare()
        for phase in (*ROLES, "rollback"):
            self.migration(phase)
        self.inspect_steps()
        require(project_files(self.args.source, self.files["previous"]["source.sha256"]) == self.projects,
                "the original examples changed")
        for role in ROLES:
            inspect_release(getattr(self.args, role), getattr(self.args, role + "_sha256"))
        require(sha(self.policy) == self.result["deliveries"]["previous"]["policy_sha256"], "retained policy changed")
        self.result["changed_programs"] = [name for name in self.projects if
            self.result["projects"]["candidate"][name]["artifacts"]["program.bin"] !=
            self.result["projects"]["previous"][name]["artifacts"]["program.bin"]]


def main():
    ap = argparse.ArgumentParser(description="Rehearse an upgrade and rollback between two trusted local releases.")
    ap.add_argument("output", type=Path)
    for role in ROLES:
        ap.add_argument("--" + role, type=Path, required=True)
        ap.add_argument("--" + role + "-sha256", required=True, help="retained SHA-256 of this release's SHA256SUMS")
    ap.add_argument("--source", type=Path, default=ROOT, help="checkout containing the previously approved examples")
    ap.add_argument("--kernel", type=Path, default=os.environ.get("PEL_LINUX_KERNEL"))
    ap.add_argument("--host-only", action="store_true", help="omit Linux guest executions for a partial rehearsal")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--keep-work", action="store_true")
    ap.add_argument("--inspect-tighter-steps", action="store_true",
                    help="replay strictly smaller constant step bounds in private copies for separate review")
    ap.add_argument("--inspect-previous-steps", action="store_true",
                    help="also inspect tighter bounds produced by the previous installation in its private copy")
    ap.add_argument("--inspect-unbounded-reasons", action="store_true",
                    help="record changed reasons for unbounded step or stack facts in the candidate review")
    args = ap.parse_args()
    if args.inspect_previous_steps and not args.inspect_tighter_steps:
        ap.error("--inspect-previous-steps needs --inspect-tighter-steps")
    if args.host_only:
        args.kernel = None
    elif not args.kernel or not args.kernel.is_file():
        ap.error("set PEL_LINUX_KERNEL or supply --kernel with a local ARM64 Linux image")
    else:
        args.kernel = args.kernel.resolve()
    output = args.output.resolve()
    args.source = args.source.resolve(strict=True)
    for role in ROLES:
        release = getattr(args, role).resolve(strict=True)
        if output.is_relative_to(release):
            ap.error("keep the rehearsal separate from both retained releases")
        setattr(args, role, release)
    if output.exists() or args.output.is_symlink() or not 1 <= args.jobs <= 64:
        ap.error("use a new output directory and 1 to 64 jobs")
    output.mkdir(parents=True)
    result = dict(schema="pel-upgrade-1", passed=False, complete=False, jobs=args.jobs, host_only=args.host_only,
                  driver_sha256=sha(Path(__file__)), inspect_tighter_steps=args.inspect_tighter_steps,
                  inspect_previous_steps=args.inspect_previous_steps,
                  inspect_unbounded_reasons=args.inspect_unbounded_reasons)
    try:
        with workspace(output, result, not args.keep_work) as scratch:
            Trial(args, scratch, result).check()
        result.update(passed=True, complete=not args.host_only)
    except (OSError, ValueError, KeyError, TypeError, tarfile.TarError) as e:
        result["error"] = str(e)
        sys.exit(str(e))
    finally:
        (output / "result.json").write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")
    with (output / "SHA256SUMS").open("x") as listing:
        for file in sorted(output.rglob("*")):
            if file.is_file() and file != Path(listing.name):
                listing.write(f"{sha(file)}  {file.relative_to(output)}\n")
    if result["review_required"]:
        print("Review previous_steps, proposed_steps, step_evidence and changed_reasons before adopting any new approvals.")
    print(f"Passed {'host-only' if args.host_only else 'full'} upgrade rehearsal in {output}")


if __name__ == "__main__":
    main()
