import argparse
import hashlib
import json
import math
from pathlib import Path
import re
import runpy
import sys


HERE = Path(__file__).resolve().parent
upgrade = runpy.run_path(str(HERE / "upgrade.py"))
checkall = runpy.run_path(str(HERE / "checkall.py"))
ROLES = upgrade["ROLES"]
require = upgrade["require"]


def equal(value, expected, label):
    require(json.dumps(value, sort_keys=True, allow_nan=False) == json.dumps(expected, sort_keys=True, allow_nan=False),
            f"inconsistent {label}")


def digest(value):
    require(re.fullmatch(r"[a-f0-9]{64}", value), "expected SHA-256")
    return value


def records(raw, reasons=False):
    data = json.loads(raw)
    scope = {"main-and-trusted": "main and every trust fn", "all": "every function"}[data["mode"]]
    lock, text = [f"# pel approve: {scope}\n"], []
    for item in data["items"]:
        stored = reasons and item["change"] == "changed"
        body = item["previous"] if stored else item["text"]
        line = item["key"] + " " + (upgrade["text_sha"](body) if stored else item["sha256"]) + "\n"
        lock.append(line)
        text.append(line + body + "\n\n")
    pair = tuple("".join(parts).encode() for parts in (lock, text))
    upgrade["approved"](*pair)
    hashes = {k: hashlib.sha256(blob).hexdigest() for k, blob in zip(("approved.lock", "approved.text"), pair)}
    review, changed = upgrade["reviewed"](raw, hashes["approved.lock"], pair if reasons else None)
    return pair, hashes, review, changed


def proposal(before, after, inputs, inspect, reasons=False):
    old, original, initial, _ = records(before)
    new, updated, final, changed = records(after, reasons)
    require(all(inputs[k] == v for k, v in original.items()) and not final["missing"]
            and initial["assumptions"] == final["assumptions"], "unreviewed inputs or missing proof facts")
    changes = {}
    if old != new:
        require(inspect, "unexpected approval change")
        changes = dict(previous=original, candidate=updated, changes=upgrade["tighter_steps"](old, new))
    return initial, final, updated["approved.lock"], changes, changed


def replays(files, role, expected):
    result = {}
    for checker in ("go", "py"):
        rows = result[checker] = {}
        prefix = f"{role}/replay/{checker}"
        logs = {k for k in files if re.fullmatch(prefix + r"[0-9]+\.log", k)}
        require(logs and logs == {f"{prefix}{i}.log" for i in range(len(logs))}, "incomplete replay logs")
        for name in sorted(logs):
            group, rejected, peak = checkall["collect"](files[name])
            require(group and not rejected and peak > 0 and not checkall["disagreements"](rows, group),
                    f"incomplete or inconsistent checker output in {name}")
            steps, size = sum(v[0] for v in group.values()), sum(v[1] for v in group.values())
            tail = files[name].read_text().splitlines()[-3:]
            require(len(tail) == 3 and tail[0] == f"ok: {len(group)} files, {steps} inference steps, {size} bytes"
                    and tail[1].startswith("axioms: ") and tail[2].startswith("guard: peak ")
                    and set(tail[1][8:].split(", ")) <= {"", "eta", "infinity", "select"},
                    f"incomplete checker summary in {name}")
            rows.update(group)
    require(result["go"] == result["py"], f"{role} checker logs disagree")
    rows = result["go"]
    equal(dict(traces=len(rows), inferences=sum(v[0] for v in rows.values()), bytes=sum(v[1] for v in rows.values())),
          expected, f"{role} replay totals")
    return rows


def proof(rows, role, project, file, expected=None, theorem=None):
    tail = f"/{role}/projects/{project}/build/{file}.holproof"
    found = [v for path, v in rows.items() if path.endswith(tail)]
    require(len(found) == 1 and (expected is None or found[0][4] == digest(expected))
            and (not theorem or theorem in found[0][5]),
            f"no matching proof of {theorem or file} in {role}/{project}")


def step_proofs(rows, role, proposals, data, projects):
    require(data["projects"].keys() == proposals.keys() and data["inferences"] > 0 and data["traces"] > 0
            and set(data["axioms"]) <= {"eta", "infinity", "select"}, "incomplete step checks")
    for name, change in proposals.items():
        bounds = {k.removesuffix(".proved.steps"): v[role] for k, v in change["changes"].items()}
        entries = data["projects"][name]
        equal({k: v["bound"] for k, v in entries.items()}, bounds, "step bounds")
        for func, entry in entries.items():
            theorem = f"pel_{func}_steps"
            equal(entry["theorem"], theorem, "step theorem")
            proof(rows, role, name, func + "_steps", entry["proof_sha256"], theorem)
            proof(rows, role, name, func + "_code", entry["code_proof_sha256"])
            size = projects[name]["report"]["linked_bytes"]
            require(0 < entry["bytes"] <= size and entry["bytes"] % 4 == 0, "invalid counted machine code size")
            machine = digest(entry["machine_sha256"])
            if entry["bytes"] == size:
                equal(machine, projects[name]["artifacts"]["program.bin"], "counted image")


class Audit:
    def __init__(self, files):
        self.files = files
        self.data = data = json.loads(files["result.json"].read_bytes())
        require(data["schema"] == "pel-upgrade-1" and data["passed"] is True and data["complete"] is True
                and data["host_only"] is False, "expected a complete Linux and host rehearsal")
        self.seen = set()
        self.replayed = {}
        self.proposals = {}
        self.previous_steps = {}
        self.reasons = {}
        require(not data.get("inspect_previous_steps") or data.get("inspect_tighter_steps") is True,
                "previous step inspection requires candidate inspection")
        require("changed_reasons" not in data or data.get("inspect_unbounded_reasons") is True,
                "changed reasons require unbounded reason inspection")
        digest(data["kernel_sha256"])
        digest(data["driver_sha256"])

    def read(self, key, rejected=False):
        stats = self.data["measurements"][key]
        require(key not in self.seen and type(stats["status"]) is int
                and (stats["status"] > 0 if rejected else stats["status"] == 0)
                and all(math.isfinite(stats[k]) and stats[k] > 0 for k in ("cpu_s", "peak_mib", "wall_s")),
                f"invalid measurement in {key}")
        self.seen.add(key)
        return self.files[key + ".log"].read_text()

    def releases(self, sources):
        data = self.data
        releases, deliveries = {}, {}
        for role, (files, hashes, facts) in sources.items():
            tools = {n: hashes["pel-tools/bin/" + n] for n in ("pel", "pel-prover", "pel-check", "pel-verify")}
            linux = hashes["pel-tools-linux-arm64/bin/pel-verify"]
            equal(linux, hashes["pel-tools/share/pel/linux-arm64/pel-verify"], "Linux verifier")
            releases[role] = dict(facts, tools=tools, linux_verifier=linux)
            deliveries[role] = upgrade["receipt"](files["demo/reviewed.json"], files["demo/candidate.pack"],
                                                  files["demo/checked.elf"], json.loads(files["demo/verification.json"].read_bytes()))
        equal(data["releases"], releases, "release identity")
        equal(data["deliveries"], deliveries, "retained receipts")
        require(releases["candidate"]["manifest_sha256"] != releases["previous"]["manifest_sha256"]
                and deliveries["candidate"]["policy_sha256"] == deliveries["previous"]["policy_sha256"],
                "expected distinct releases under the same policy")
        policy = sources["previous"][0]["demo/reviewed.json"]
        ids = {role: value["tools"]["pel-verify"] for role, value in releases.items()}
        for key in ("receivers", "refused", "linux"):
            equal(sorted(data[key]), sorted(ROLES), key)
        for role in ROLES:
            equal(data["receivers"][role], deliveries, f"{role} decisions")
            for label in ROLES:
                decision = json.loads(self.read(f"verify-{role}-{label}"))
                files = sources[label][0]
                actual = upgrade["receipt"](policy, files["demo/candidate.pack"], files["demo/checked.elf"], decision)
                equal(actual, deliveries[label], "cross-version verification")
                if label != role:
                    lines = self.read(f"linux-{role}-{label}").splitlines()
                    sha = actual["elf_sha256"]
                    require(lines[-2:] == [f"PEL LINUX VERIFIED {actual['inference_steps']} {sha}", "PEL LINUX PASS 8"],
                            f"incomplete guest execution on {role}")
                    equal(data["linux"][role], dict(delivery=label, cases=8, sha256=sha), "guest results")
            bad = json.loads(self.read(f"reject-{role}", True))
            require(bad["verified"] is False and bad["error"] == data["refused"][role] == "machine model differs from policy",
                    "rejected policy not confirmed")
        prior = deliveries["previous"]
        ids_to_withdraw = dict(verifier=ids["previous"], policy=prior["policy_sha256"], model=prior["model_sha256"])
        equal(data["withdrawal"], {k: upgrade["withdrawal"](deliveries, data["receivers"], ids, {v})
                                   for k, v in ids_to_withdraw.items()}, "withdrawal decisions")
        equal(data["inputs"], upgrade["project_inputs"](sources["previous"][0]["source.sha256"]), "original inputs")

    def migration(self, phase, name, inputs):
        rollback = phase == "rollback"
        role = "previous" if rollback else phase
        key = phase + "-" + name + "-"
        if rollback and name in self.previous_steps:
            inputs = inputs | self.previous_steps[name]["candidate"]
        inspect = not rollback and self.data.get(
            "inspect_tighter_steps" if phase == "candidate" else "inspect_previous_steps"
        ) is True
        reasons = phase == "candidate" and self.data.get("inspect_unbounded_reasons") is True
        before, after, lock, changes, changed = proposal(self.read(key + "review"), self.read(key + "reviewed"),
                                                         inputs, inspect, reasons)
        if changes:
            target = self.proposals if phase == "candidate" else self.previous_steps
            target[name] = changes
        if changed:
            self.reasons[name] = changed
        row = dict(before=before, after=after)
        original = self.data["projects"][role][name]
        for step in (("return",) if rollback else ("fresh", "repeat")):
            require(self.read(key + step).strip(), "empty build log")
            row[step] = upgrade["profile"](self.files[key + step + ".tsv"], step != "fresh")
            raw = self.read(key + step + "-report")
            updates = changes.get("changes", {}) if step == "fresh" else {}
            summary = upgrade["report"](raw, before, lock, updates)
            if step != "fresh":
                equal(summary, dict(original["report"], updated_facts=[]), f"{key}{step} report")
                continue
            artifacts = original["artifacts"]
            expected = upgrade["expected_outputs"](summary, artifacts)
            for value in expected.values():
                digest(value)
            proof(self.replayed[role], role, name, "program", expected["program.holproof"], summary["contract_theorem"])
            for item in summary["targets"]:
                if item["entry_theorem"]:
                    proof(self.replayed[role], role, name, "traces", theorem=item["entry_theorem"])
            row.update(report=summary, artifacts=expected)
        equal(self.data["projects"][phase][name], row, key + "results")

    def projects(self):
        data = self.data
        phases = (*ROLES, "rollback")
        equal(sorted(data["projects"]), sorted(phases), "migration phases")
        equal(sorted(data["replay"]), sorted(ROLES), "replay phases")
        for role in ROLES:
            summary = upgrade["replay"](self.read(role + "-replay"))
            equal(data["replay"][role], summary, "independent replay")
            self.replayed[role] = replays(self.files, role, summary)
        for phase in phases:
            equal(sorted(data["projects"][phase]), sorted(data["inputs"]), f"{phase} projects")
            for name, inputs in sorted(data["inputs"].items()):
                self.migration(phase, name, inputs)
        images = {role: {n: row["artifacts"]["program.bin"] for n, row in data["projects"][role].items()} for role in ROLES}
        changed = [n for n in sorted(data["inputs"]) if images["previous"][n] != images["candidate"][n]]
        equal(data["changed_programs"], changed, "image changes")
        equal(data.get("previous_steps", {}), self.previous_steps, "previous step proposals")
        equal(data.get("proposed_steps", {}), self.proposals, "step proposals")
        equal(data.get("changed_reasons", {}), self.reasons, "unbounded reason changes")
        equal(data.get("review_required", False), bool(self.proposals or self.reasons), "review status")

    def steps(self, sources):
        comparisons = upgrade["step_comparison"](self.previous_steps, self.proposals)
        if not comparisons:
            require("step_evidence" not in self.data, "unexpected step inspection")
            return
        evidence = self.data["step_evidence"]
        digest(evidence["reader_sha256"])
        for role in ROLES:
            data = json.loads(self.read(role + "-steps"))
            checker = sources[role][1]["pel-tools/share/pel/hol/check.py"]
            equal(evidence[role], dict(data, checker_sha256=checker), "step reader logs")
            step_proofs(self.replayed[role], role, comparisons, data, self.data["projects"][role])

    def check(self, sources):
        self.releases(sources)
        self.projects()
        self.steps(sources)
        require(self.seen == self.data["measurements"].keys(), "unexpected measurements")
        return dict(schema="pel-upgrade-audit-1", consistent=True, measurements=len(self.seen),
                    projects=sorted(self.data["inputs"]), replay=self.data["replay"],
                    changed_programs=self.data["changed_programs"], review_required=bool(self.proposals or self.reasons),
                    proposed_steps=self.proposals, previous_steps=self.previous_steps, changed_reasons=self.reasons)


def audit(root, pin, releases):
    listing = upgrade["check_file"](root, "SHA256SUMS", pin)
    files = upgrade["contents"](root, upgrade["manifest"](listing.read_text()))
    trial = Audit(files)
    sources = {role: upgrade["inspect_release"](*releases[role]) for role in ROLES}
    result = trial.check(sources)
    result.update(manifest_sha256=pin, releases={k: v[1] for k, v in releases.items()},
                  result_sha256=upgrade["sha"](files["result.json"]))
    return result


def main():
    ap = argparse.ArgumentParser(description="Cross-check retained full upgrade logs against three separate SHA-256 pins.")
    ap.add_argument("rehearsal", type=Path)
    ap.add_argument("--sha256", required=True)
    for role in ROLES:
        ap.add_argument("--" + role, type=Path, required=True)
        ap.add_argument("--" + role + "-sha256", required=True)
    args = ap.parse_args()
    try:
        releases = {k: (getattr(args, k).resolve(strict=True), getattr(args, k + "_sha256")) for k in ROLES}
        data = audit(args.rehearsal.resolve(strict=True), args.sha256, releases)
    except (OSError, ValueError, KeyError, TypeError, IndexError, AttributeError) as e:
        sys.exit(f"Upgrade audit failed: {e}")
    print(json.dumps(data, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
