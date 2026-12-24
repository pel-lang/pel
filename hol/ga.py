import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / "target/release"
PEL = BIN / "pel"
ENV = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
ENV.update(PEL_CACHE=str(ROOT / "build/ga-cache"), PEL_JOBS="2")


def run(*args, cwd=ROOT, env=None, error=None, data=None):
    proc = subprocess.run(args, cwd=cwd, env=ENV if env is None else env, input=data,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=1200)
    out = proc.stdout.decode(errors="replace")
    if (error is None and proc.returncode != 0) or (error is not None and
                                                   (proc.returncode != 1 or error not in out)):
        raise AssertionError(f"{args} returned {proc.returncode}, expected {error or 'success'}\n{out[-3000:]}")
    return out


def project(work, name, dest=None):
    return shutil.copytree(ROOT / "examples" / name, work / (dest or name),
                           ignore=shutil.ignore_patterns("build", "__pycache__"))


def exact(work):
    p = project(work, "firsttab")
    b = p / "build"
    run(PEL, "build", p)
    report = json.loads((b / "main.freedom.json").read_text())
    assert report["result"]["fixed"] and report["bytes"][0]["fixed"] == "all"
    assert report["ranges"][0]["writes"] == "out[0..r]" and "marked" not in report
    assert "pel_main_unique_out" in (b / "main_facts.thy").read_text()
    assert info(p)["change_limits"] == ["out[0..r]"]
    for s in (b"", b"\t", b"123", b"ab\tcd\t", b"\0\xff\t1"):
        r = subprocess.run([b / p.name], input=s, stdout=subprocess.PIPE, check=True, timeout=5)
        assert r.stdout == s.partition(b"\t")[0]
    run(sys.executable, "-I", "-B", ROOT / "hol/roundtrip.py", p, b)
    run(sys.executable, "-I", "-B", ROOT / "hol/checkall.py", "--go", BIN / "pel-check",
        "--jobs", "1", "--log", work / "log", b)
    face = p / "main.peli"
    loosen = face.read_text().split(",\n        forall j in r..out.len()")[0] + ";\n"
    face.write_text(loosen)
    msg = run(PEL, "build", p, error="could not prove uniqueness of out[r..]")
    assert "firsttab/main.peli:1" in msg and "free out[r..]" in msg
    assert "allows both" not in msg and "false when" not in msg
    assert "false when" not in (b / "main.freedom.json").read_text()
    face.write_text(loosen.removesuffix(";\n") + "\n    free out[r..];\n")
    run(PEL, "build", p)
    run(PEL, "approve", p)
    assert "main.free " in (p / "approved.lock").read_text()
    assert json.loads((b / "main.freedom.json").read_text())["marked"] == "free out[r..]"


def info(p, pel=PEL, env=None):
    return json.loads(run(pel, "report", p, "--json", env=env))


def interfaces(work):
    for name in ("checksum", "hex"):
        p = work / name
        p.mkdir()
        source = ROOT / "benchmarks/trial" / name
        src = p / "main.pel"
        body = (source / "main.pel").read_text()
        shutil.copyfile(source / "main.peli", p / "main.peli")
        src.write_text(body)
        first = approved(p)
        src.write_text(body[body.index("pub fn main"):])
        run(PEL, "build", p)
        second = info(p)
        assert first["targets"] == second["targets"] and first["steps_bound"] == second["steps_bound"]
        assert first["lock_sha256"] == second["lock_sha256"] and second["main_fixed"]
        run(sys.executable, "-I", "-B", ROOT / "hol/roundtrip.py", p, p / "build")
        if name == "hex":
            src.write_text(body.replace("87 + n", "55 + n"))
            run(PEL, "build", p, error="second meaning for ascii4")
            run(PEL, "report", p, error="no successful build receipt")


def producer(work):
    import fcntl
    import hashlib
    from concurrent.futures import ThreadPoolExecutor
    p = project(work, "firsttab")
    b = p / "build"
    src = p / "main.pel"
    face = p / "main.peli"
    correct = src.read_text()

    def build(*extra, kind=None):
        status = subprocess.run([PEL, "build", p, "--json", *extra], cwd=work,
                                env=dict(ENV, PEL_PROOF_CACHE_MB="0"),
                                capture_output=True, timeout=180)
        data = json.loads(status.stdout)
        assert data["schema"] == "pel-build-1" and data["build_id"]
        assert status.returncode == (1 if kind else 0), data
        if kind:
            assert not data["ok"] and data["report"] is None and data["error"]["kind"] == kind, data
        else:
            assert data["ok"] and data["error"] is None and not data["failed_goals"]
            assert data["report"] == info(p) and data["report"]["build_id"] == data["build_id"]
        return data

    approved(p)
    before = [(path, path.read_bytes()) for path in (p / "approved.lock", p / "approved.text",
                                                       b / "firsttab", b / "firsttab.linux", b / "firsttab.serve")]
    with (b / ".pel-lock").open("r+") as locked:
        fcntl.flock(locked, fcntl.LOCK_EX)
        build(kind="busy")
    contract = face.read_text()
    face.write_text(contract.replace("== 9", "== 10").replace("!= 9", "!= 10"))
    build(kind="approval")
    face.write_text(contract)
    src.write_text(correct.replace("if input[i] == 9", "if input[i] == 10"))
    build("--timeout", "0.2", kind="timeout")
    build("--memory-mb", "1", kind="memory")
    failure = build(kind="proof")
    labels = json.loads((b / "main.link.json").read_text())
    assert labels["schema"] == "pel-link-1" and labels["build_id"] == failure["build_id"]
    goals = failure["failed_goals"]
    assert goals and all(g["function"] == "main" and g["hash"] and g["label"] for g in goals)
    assert all(g["source"]["file"] == str(src) for g in goals)
    src.write_text("pub fn main(\n")
    assert not build(kind="build")["failed_goals"]
    assert all(path.read_bytes() == data for path, data in before)
    run(PEL, "report", p, error="no successful build receipt")
    src.write_text(correct)
    success = build("--timeout", "600", "--memory-mb", "4096")
    assert success["report"]["main_fixed"] and success["peak_process_mib"] > 0
    assert all(path.read_bytes() == data for path, data in before)
    assert not list(b.glob(".pel-stage-*"))
    assert any(r["status"] == "replayed" for r in json.loads((b / "main.link.json").read_text())["labels"])
    cached = Path(ENV["PEL_CACHE"])
    model = next(Path(line).parent for line in (b / "main_face.uses").read_text().splitlines()
                 if Path(line).parent.parent == cached)
    moved = shutil.copytree(model, work / "moved cache" / model.name)
    proof = moved / "trace.holproof"
    digest = hashlib.sha256(proof.read_bytes()).hexdigest()
    proof.unlink()
    other = project(work, "upcase", "parallel")
    env = dict(ENV, PEL_CACHE=str(moved.parent))
    with ThreadPoolExecutor(max_workers=2) as pool:
        logs = list(pool.map(lambda d: run(PEL, "build", d, env=env), (p, other)))
    assert sum("proving the trace theory" in log for log in logs) == 1
    assert hashlib.sha256(proof.read_bytes()).hexdigest() == digest
    assert str(moved / "base.lib") in (moved / "arm.uses").read_text()
    replay = run(sys.executable, "-I", "-B", ROOT / "hol/checkall.py", "--go", BIN / "pel-check",
                 "--jobs", "1", "--log", work / "moved proof logs", other / "build", env=env)
    assert "unchecked: 0" in replay and "checked: 0 traces" not in replay
    assert "building the machine model" not in run(PEL, "build", other, env=env)
    run(PEL, "policy", p, "-o", work / "recovered.json", env=env)
    incomplete = work / "incomplete"
    incomplete.mkdir()
    driver = incomplete / "pel"
    shutil.copy2(PEL, driver)
    (incomplete / "pel-prover").symlink_to("/usr/bin/true")
    missing = project(work, "upcase", "missing")
    run(driver, "build", missing, env=dict(env, PEL_CACHE=str(work / "empty")), error="pel-prover did not produce")
    run(driver, "build", missing, env=env, error="pel-prover did not produce")
    run(driver, "report", missing, env=env, error="no successful build receipt")
    run(PEL, "build", missing, env=env)
    assert info(missing, env=env)["main_fixed"]


def evidence(work):
    import hashlib
    p = project(work, "upcase")
    b = p / "build"
    initial = dict(ENV, PEL_OPT="basic")
    run(PEL, "build", p, env=initial)
    r = info(p)
    assert r["schema"] == "pel-report-1" and r["approval"] == "none"
    assert r["main_fixed"] and r["exact"] and r["steps_bound"] and r["stack_bytes"] == 0
    assert not r["assumptions"] and not r["independently_verified"] and not r["free"]
    assert [t["entry_theorem"] for t in r["targets"]] == [None, "program_traces", "program_serves"]
    for t in r["targets"]:
        assert hashlib.sha256((b / t["file"]).read_bytes()).hexdigest() == t["sha256"]
    assert "Independent replay" in run(PEL, "report", p)
    run(PEL, "approve", p)
    run(PEL, "report", p, error="stale build receipt")
    run(PEL, "build", p, env=initial)
    r = info(p)
    assert r["approval"] == "main-and-trusted"
    assert r["lock_sha256"] == hashlib.sha256((p / "approved.lock").read_bytes()).hexdigest()
    approved_text = p / "approved.text"
    stored = approved_text.read_text()
    approved_text.write_text(stored.split("\n\n", 1)[1])
    run(PEL, "build", p, error="approved.text does not agree")
    approved_text.write_text(stored + "unexpected item\n")
    run(PEL, "build", p, error="entries missing")
    approved_text.write_text(stored)
    run(PEL, "build", p, env=dict(ENV, PEL_EXACT="0"), error="main.exact_mode")
    run(PEL, "build", p, env=initial)
    linux = b / "upcase.linux"
    image = linux.read_bytes()
    linux.write_bytes(image[:-1])
    run(PEL, "report", p, "--json", error="stale build receipt")
    linux.write_bytes(image)
    src = p / "main.pel"
    src.write_text(src.read_text().replace("if 97 <= c && c <= 122", "if 96 < c && c < 123"))
    run(PEL, "report", p, error="stale build receipt")
    run(PEL, "build", p)
    r2 = info(p)
    assert r2["linked_bytes"] < r["linked_bytes"] and r2["steps_bound"] != r["steps_bound"]
    assert r2["lock_sha256"] != r["lock_sha256"]
    assert r2["updated_facts"] == ["main.proved.steps"]
    assert r2["result_fixed"] and r2["bytes_fixed"] and r2["change_limits"]
    assert r2["lock_sha256"] == hashlib.sha256((p / "approved.lock").read_bytes()).hexdigest()
    p = project(work, "trusted")
    run(PEL, "build", p)
    r = info(p)
    assert r["assumptions"] == ["copy"] and r["stack_bytes"] is None
    assert all(t["entry_theorem"] is None for t in r["targets"])
    assert len(r["targets"]) == 2
    p = project(work, "given_signed")
    source = p / "smax.pel"
    extra = p / "support files"
    extra.mkdir()
    for suffix in ("code", "lemmas", "proof"):
        name = "smax." + suffix
        (p / name).rename(extra / suffix)
        source.write_text(source.read_text().replace(name, "support files/" + suffix))
    run(PEL, "build", p)
    assert info(p)["given"] == ["smax"]
    for path in sorted(extra.iterdir()):
        original = path.read_bytes()
        path.write_bytes(original + b"\n")
        run(PEL, "report", p, error="stale build receipt")
        path.write_bytes(original)
    assert info(p)["main_fixed"]
    p = project(work, "onelabel")
    run(PEL, "build", p)
    assert info(p)["main_fixed"]
    goal = p / "main.13.assert.goal.thy"
    reviewed = goal.read_bytes()
    goal.write_bytes(reviewed.replace(b"-- hash: ", b"-- hash: stale-"))
    run(PEL, "build", p, error="goal changed since it was written")
    assert not (p / "build/report.json").exists()
    goal.write_bytes(reviewed)
    run(PEL, "build", p)
    assert info(p)["main_fixed"]
    (p / "main.13.assert.proof").unlink()
    run(PEL, "report", p, error="stale build receipt")
    p = project(work, "utf8")
    run(PEL, "build", p)
    r = info(p)
    assert r["stack_bytes"] == 192 and r["steps_bound"] is None
    assert "| utf8 | 6 | 8 (36) | 0 | 0 | 42 |" in run(sys.executable, "-I", ROOT / "hol/reads.py", "utf8")
    p = project(work, "upcase", "timing")
    b = p / "build"
    config = p / "pel.toml"
    config.write_text("constant_time = true\n")
    custom = work / "ct.py"
    env = dict(ENV, PEL_CT=str(custom))
    run(PEL, "build", p, env=env, error="is not found")
    assert not list(b.glob("*.thy"))
    custom.write_text("raise SystemExit(1)\n")
    run(PEL, "build", p, env=env, error="program_ct is not proved")
    assert not any((b / name).exists() for name in ("timing", "timing.linux", "timing.serve", "report.json"))
    custom.write_text("raise SystemExit(0)\n")
    (b / "ct").mkdir(exist_ok=True)
    (b / "ct/program_ct.holproof").write_text("old proof")
    run(PEL, "build", p, env=env, error="program_ct is not proved")
    run(PEL, "approve", p)
    assert "main.constant_time " in (p / "approved.lock").read_text()
    config.write_text("constant_time = false\n")
    run(PEL, "build", p, error="main.constant_time")
    run(PEL, "report", p, error="no successful build receipt")
    p = project(work, "upcase", "rollback")
    b = p / "build"
    run(PEL, "build", p, env=initial)
    before = (b / "rollback.linux").read_bytes()
    config = p / "pel.toml"
    config.write_text("constant_time = true\n")
    run(PEL, "approve", p)
    before_lock = (p / "approved.lock").read_bytes()
    src = p / "main.pel"
    src.write_text(src.read_text().replace("if 97 <= c && c <= 122", "if 96 < c && c < 123"))
    run(PEL, "build", p, env=env, error="program_ct is not proved")
    assert (p / "approved.lock").read_bytes() == before_lock
    assert (b / "rollback.linux").read_bytes() == before
    run(PEL, "report", p, error="no successful build receipt")
    p = project(work, "upcase", "loose")
    run(PEL, "build", p, env=dict(ENV, PEL_EXACT="0"))
    r = info(p)
    assert not r["exact"] and r["loose_reason"] == "PEL_EXACT=0"


def approved(p, pel=PEL, env=None):
    run(pel, "build", p, env=env)
    run(pel, "approve", p, env=env)
    run(pel, "build", p, env=env)
    return info(p, pel, env)


def delivery(work):
    import hashlib
    import zipfile
    producer = work / "producer"
    producer.mkdir()
    receiver = work / "receiver"
    receiver.mkdir()
    verifier = Path(shutil.copy2(BIN / "pel-verify", receiver))
    policy = receiver / "reviewed.json"
    original = receiver / "one.pack"
    alternate = receiver / "two.pack"
    p = project(producer, "upcase", "application with spaces")
    b = p / "build"
    initial = dict(ENV, PEL_OPT="basic")
    run(PEL, "build", p, env=initial)
    run(PEL, "pack", p, "-o", original, error="pel approve")
    assert not original.exists()
    run(PEL, "approve", p)
    run(PEL, "build", p, env=initial)
    run(PEL, "policy", p, "-o", policy)
    cost_policy = producer / "with-steps.json"
    run(PEL, "policy", p, "-o", cost_policy, "--pin-steps")
    assert "meets_in" in json.loads(cost_policy.read_text())["counted_steps"]
    first = info(p)
    first_elf = (b / (p.name + ".linux")).read_bytes()
    run(PEL, "pack", p, "-o", original)
    run(PEL, "pack", p, "-o", original, error="output must be a new file")
    run(PEL, "pack", p, "-o", producer / "repeat.pack")
    assert original.read_bytes() == (producer / "repeat.pack").read_bytes()
    spec = json.loads(policy.read_text())
    assert "spec_lower" in spec["review"] and spec["axioms"] == ["eta", "infinity", "select"]
    assert "program_machine_code" in spec["theorem_sha256"] and "program_traces" in spec["theorem_sha256"]
    assert str(work) not in policy.read_text()
    src = p / "main.pel"
    body = src.read_text()
    src.write_text(body.replace("if 97 <= c && c <= 122", "if 96 < c && c < 123"))
    run(PEL, "pack", p, "-o", alternate, error="stale build receipt")
    run(PEL, "build", p)
    second = info(p)
    assert first["linked_bytes"] > second["linked_bytes"]
    assert (b / "main_steps.holproof").exists() and (b / "main_facts.holproof").exists()
    run(PEL, "pack", p, "-o", alternate)
    model = producer / "shared.model"
    thin = producer / "smaller.pack"
    run(PEL, "model", p, "-o", model)
    run(PEL, "pack", p, "-o", thin, "--model", model)
    assert thin.stat().st_size * 4 < alternate.stat().st_size
    second_elf = (b / (p.name + ".linux")).read_bytes()
    assert second_elf != first_elf
    clean = dict(PATH="/nonexistent", TMPDIR=str(work))
    def verify(*args, error=None):
        return run(verifier, *args, cwd=receiver, env=clean, error=error)
    assert sorted(x.name for x in receiver.iterdir()) == ["one.pack", "pel-verify", "reviewed.json", "two.pack"]
    verify(original, error="separate --policy")
    assert json.loads(verify(original, "--json", error="separate --policy"))["verified"] is False
    verify(original, "--policy", cost_policy)
    verify(alternate, "--policy", cost_policy, error="counted step theorem differs")
    verify(thin, "--policy", policy, error="needs --model")
    verify(thin, "--policy", policy, "--model", alternate, error="unexpected or missing proof entry")
    small = json.loads(verify(thin, "--model", model, "--policy", policy, "--json"))
    assert small["verified"] and small["elf_sha256"] == hashlib.sha256(second_elf).hexdigest()
    reports = json.loads(verify(original, alternate, "--policy", policy, "--json"))
    assert all(r["verified"] and r["inference_steps"] > 0 for r in reports)
    assert reports[0]["shared_model_proofs"] == 0 and reports[1]["shared_model_proofs"] > 0
    assert reports[0]["policy_sha256"] == reports[1]["policy_sha256"] == hashlib.sha256(policy.read_bytes()).hexdigest()
    assert reports[0]["elf_sha256"] == hashlib.sha256(first_elf).hexdigest()
    assert reports[1]["elf_sha256"] == hashlib.sha256(second_elf).hexdigest()
    out = receiver / "verified.elf"
    verify(original, "--policy", policy, "--extract", out)
    assert out.read_bytes() == first_elf and os.access(out, os.X_OK)
    verify(alternate, "--policy", policy, "--elf", out, error="supplied ELF differs")
    run(PEL, "verify", original, "--policy", policy, "--elf", out)
    changed = project(producer, "upcase", "different-spec")
    (changed / "main.pel").write_text(body.replace("97 <= c && c <= 122", "96 < c && c < 123", 1))
    approved(changed, env=initial)
    assert (changed / "build/different-spec.linux").read_bytes() == first_elf
    other = receiver / "changed.pack"
    run(PEL, "pack", changed, "-o", other)
    refused = receiver / "refused.elf"
    verify(other, "--policy", policy, "--extract", refused, error="contract differs from policy")
    assert not refused.exists()
    wrong = receiver / "wrong.policy"
    for field, text in (("model_sha256", "machine model differs"), ("definitions_sha256", "theorem definitions differ")):
        wrong.write_text(policy.read_text().replace(spec[field], "0" * 64))
        verify(original, "--policy", wrong, error=text)
    wrong.write_text(policy.read_text().replace(spec["theorem_sha256"]["program_traces"], "0" * 64))
    verify(original, "--policy", wrong, error="program_traces differs")
    for at, message in ((24, "ELF header"), (300, "ELF code"), (None, "missing checked theorem")):
        with zipfile.ZipFile(original) as z, zipfile.ZipFile(other, "w") as tmp:
            assert z.namelist()[0] == "program.elf"
            assert all(str(work) not in f for f in z.namelist())
            for k, name in enumerate(z.namelist()):
                if at is None and k == len(z.namelist()) - 1:
                    continue
                data = z.read(name)
                if name == "program.elf" and at is not None:
                    data = data[:at] + bytes([data[at] ^ 1]) + data[at + 1:]
                tmp.writestr(name, data)
        verify(other, "--policy", policy, "--extract", refused, error=message)
        assert not refused.exists()
    trusted = project(producer, "trusted")
    run(PEL, "build", trusted)
    run(PEL, "pack", trusted, "-o", refused, error="trusted functions")
    run(PEL, "approve", p, env=dict(ENV, PEL_EXACT="0"))
    run(PEL, "build", p, env=dict(ENV, PEL_EXACT="0"))
    run(PEL, "pack", p, "-o", refused, error="exact contracts")
    assert not refused.exists()


def entries(work):
    """Refuse a proved statement about a whole program that asks for more than it may."""
    import zipfile
    verifier = BIN / "pel-verify"
    for example, claim, image, stem, flags in (
            ("upcase", "program_traces", "linux", "linux", ()),
            ("upcase", "program_serves", "served", "serve", ("--serve",)),
            ("count", "program_serves", "served", "serve", ("--serve",)),
            ("filekv", "program_file", "file", "linux", ())):
        label = example + "-" + claim
        p = project(work, example, label)
        (p / "main.law").unlink(missing_ok=True)
        b = p / "build"
        approved(p)
        good, policy, bad = (work / (label + end) for end in (".pack", ".json", "-bad.pack"))
        note = run(PEL, "policy", p, "-o", policy, *flags).partition("They were not compared: ")[2]
        assert note.strip() and not {claim, "program_machine_code"} & set(note.strip().split(", "))
        run(PEL, "pack", p, "-o", good, *flags)
        run(verifier, good, "--policy", policy)
        text = (b / "traces.thy").read_text()
        head = "theorem " + claim + ":"
        assert text.count(head) == 1
        stated = text.partition(head)[2].partition("\nproof")[0]
        given = "/\\ aligned p /\\"
        assert stated.count(given) == 1
        bound = re.fullmatch(r"\s*!([^.]*)\..*==>\s*(!(\w+) (\w+)\. .*)", stated, re.S)
        names, reached, last, trace = bound.groups()
        reached, names = " ".join(reached.split()), " ".join(f'"{x}"' for x in names.split())
        text = text.replace(head, "theorem program_honest:").replace("apply " + claim + " ", "apply program_honest ")
        text += (f"\n{head}{stated.replace(given, given + ' r 5 = 7 /\\')}\n"
                 f'proof\n  intro\n  have all "{reached}" {{ apply program_honest {names} >> assumption }}\n'
                 f'  apply all "{last}" "{trace}" >> assumption\nqed\n')
        src, proof, code = (work / (label + end) for end in (".thy", ".holproof", ".bin"))
        src.write_text(text)
        uses = [x for f in (b / "traces.uses").read_text().splitlines() for x in ("--use", f)]
        run(BIN / "pel-prover", *uses, "--save", work / (label + ".lib"), src,
            "--require", claim, "--bytes", image + "_machine", code, "--export", proof)
        assert code.read_bytes() == (b / (stem + ".bin")).read_bytes()
        honest, changed = (b / "traces.holproof").read_bytes(), 0
        with zipfile.ZipFile(good) as before, zipfile.ZipFile(bad, "w") as after:
            for entry in before.infolist():
                data = before.read(entry)
                if data == honest:
                    data = proof.read_bytes()
                    changed += 1
                after.writestr(entry, data)
        assert changed == 1
        out = work / (label + ".elf")
        run(verifier, bad, "--policy", policy, "--extract", out, error="unexpected " + claim)
        assert not out.exists()
        shutil.copyfile(proof, b / "traces.holproof")
        forged = work / (label + "-bad.json")
        run(verifier, "--write-policy", p, "-o", forged, *flags, error="unexpected " + claim)
        assert not forged.exists()


def review(work):
    import hashlib

    def proposal(p, *args):
        state = json.loads(run(PEL, "review", p, *args, "--json"))
        assert state["schema"] == "pel-review-1" and len(state["proposed_lock_sha256"]) == 64
        assert state["changes"] == sum(i["change"] != "same" for i in state["items"])
        for item in state["items"]:
            if item["text"] is not None:
                assert hashlib.sha256(item["text"].encode()).hexdigest() == item["sha256"]
        return state

    p = project(work, "exact_copy", "copy app")
    public = p / "copy.pel"
    lock = p / "approved.lock"
    text = p / "approved.text"
    initial = proposal(p, "--all")
    assert initial["mode"] == "all" and initial["previous_mode"] is None and not initial["assumptions"]
    assert sorted(initial["missing_facts"]) == ["copy", "main"] and not lock.exists() and not text.exists()
    run(PEL, "approve", p, "--expect", initial["proposed_lock_sha256"], error="differs from the reviewed hash")
    assert not lock.exists() and not text.exists()
    run(PEL, "approve", p, "--all", "--expect", initial["proposed_lock_sha256"])
    prior = lock.read_bytes(), text.read_bytes()
    same = proposal(p)
    assert same["changes"] == 0 and hashlib.sha256(prior[0]).hexdigest() == same["previous_lock_sha256"] == initial["proposed_lock_sha256"]
    original = public.read_text()
    public.write_text(original.replace("pub fn copy", "pub trust fn copy"))
    change = proposal(p)
    assert change["assumptions"] == ["copy"] and change["changes"] == 1
    assert next(i for i in change["items"] if i["key"] == "copy.assumption")["change"] == "added"
    assert "trust fn copy" in run(PEL, "review", p)
    run(PEL, "approve", p, "--expect", initial["proposed_lock_sha256"], error="differs from the reviewed hash")
    run(PEL, "build", p, error="copy.assumption")
    assert (lock.read_bytes(), text.read_bytes()) == prior
    public.write_text(original)
    run(PEL, "build", p, error="main.proved.steps is unbounded")
    recorded = proposal(p)
    assert any(i["key"] == "main.proved.steps" and i["text"].startswith("unbounded") for i in recorded["items"])
    assert (lock.read_bytes(), text.read_bytes()) == prior
    run(PEL, "approve", p, "--expect", recorded["proposed_lock_sha256"])
    run(PEL, "build", p)
    report = info(p)
    facts = proposal(p)
    assert not facts["missing_facts"] and any(i["kind"] == "fact" for i in facts["items"])
    assert facts["proposed_lock_sha256"] == report["lock_sha256"] and report == info(p)
    text.write_text(text.read_text() + "extra\n")
    run(PEL, "review", p, "--json", error="entries missing")
    utf = project(work, "utf8")
    original = proposal(utf)
    assert {"spec.utf8_1", "spec.utf8_2", "spec.utf8_3", "spec.utf8_4", "spec.tail"} <= {i["key"] for i in original["items"]}
    run(PEL, "approve", utf, "--expect", original["proposed_lock_sha256"])
    spec = utf / "rfc3629.peli"
    spec.write_text(spec.read_text().replace("b <= 191", "b <= 190", 1))
    after = proposal(utf)
    row, = [i for i in after["items"] if i["change"] != "same"]
    assert row["key"] == "spec.tail" and "191" in row["previous"] and "190" in row["text"]
    run(PEL, "approve", utf, "--expect", original["proposed_lock_sha256"], error="differs from the reviewed hash")
    assert proposal(project(work, "add"))["items"]


def observations(work):
    import runpy
    verifier = BIN / "pel-verify"
    p = project(work, "exact_copy", "identity")
    config = p / "pel.toml"
    driver = 'path = "driver"\n'
    timed = driver + "constant_time = true\n"
    config.write_text(timed + "constant_time = false\n")
    run(PEL, "build", p, error="duplicate constant_time")
    config.write_text(timed)
    first = approved(p)
    assert first["timing_theorem"] == "program_ct" and first["exact"] and first["main_fixed"]
    assert not first["free"] and not first["open"]
    policy = work / "observations.json"
    original, revised = work / "original.pack", work / "revised.pack"
    run(PEL, "policy", p, "-o", policy)
    claim = json.loads(policy.read_text())
    assert "program_observations" in claim["theorem_sha256"] and "obs_z pel_main_spec" in claim["observations"]
    run(PEL, "pack", p, "-o", original)
    src = p / "main.pel"
    src.write_text(src.read_text().replace("    let r = copy", "    if input.len() == 0 {\n        return 0;\n    }\n    let r = copy"))
    run(PEL, "build", p, env=dict(ENV, PEL_APPROVED="1"))
    run(PEL, "pack", p, "-o", revised)
    results = json.loads(run(verifier, original, revised, "--policy", policy, "--json"))
    assert results[0]["elf_sha256"] != results[1]["elf_sha256"]
    assert all(r["verified"] and "program_observations" in r["checked_theorems"] for r in results)
    checked = work / "checked.elf"
    run(verifier, revised, "--policy", policy, "--extract", checked)
    image = p / "build/identity.linux"
    assert image.read_bytes() == checked.read_bytes()
    if os.environ.get("PEL_LINUX_KERNEL"):
        vm = runpy.run_path(str(ROOT / "hol/linux.py"))
        cases = ((label, exe, data, data if expected is not None else None, terminal)
                 for label, exe, data, expected, terminal in vm["smoke"](None))
        text = vm["test"](os.environ["PEL_LINUX_KERNEL"], cases, (BIN / "linux-arm64/pel-verify", revised, policy))
        assert f"PEL LINUX VERIFIED {results[1]['inference_steps']} {results[1]['elf_sha256']}" in text
        print("Linux observations verified", flush=True)
    elif os.environ.get("PEL_REQUIRE_LINUX") == "1":
        raise SystemExit("set PEL_LINUX_KERNEL to check observations on Linux")
    else:
        print("Linux observations skipped. Set PEL_LINUX_KERNEL to include them.", flush=True)
    config.write_text(driver)
    run(PEL, "build", p, error="main.constant_time")
    run(PEL, "approve", p)
    run(PEL, "build", p)
    assert image.read_bytes() == checked.read_bytes() and info(p)["timing_theorem"] is None
    missing = work / "without.pack"
    run(PEL, "pack", p, "-o", missing)
    refused = work / "refused"
    run(verifier, missing, "--policy", policy, "--extract", refused, error="missing checked theorem program_observations")
    assert not refused.exists()
    other = work / "branch"
    other.mkdir()
    (other / "main.pel").write_text("""pub fn main(input: &[u8], out: &mut [u8]) -> (r: usize)
    requires input.len() <= out.len()
    ensures
        input.len() == 0 ==> r == 0,
        input.len() > 0 && input[0] == 0 ==> r == 0,
        input.len() > 0 && input[0] != 0 ==> r == 1,
        forall j in 0..out.len(): out[j] == old(out)[j],
{
    if input.len() == 0 { return 0; }
    if input[0] == 0 { return 0; }
    return 1;
}
""")
    (other / "pel.toml").write_text(driver)
    run(PEL, "build", other)
    assert info(other)["main_fixed"]
    previous = (other / "build/branch.linux").read_bytes()
    (other / "pel.toml").write_text(timed)
    problem = run(PEL, "build", other, error="program_ct is not proved")
    assert "unresolved slice reads in the observation expression for s_input" in problem
    assert (other / "build/branch.linux").read_bytes() == previous
    run(PEL, "report", other, error="no successful build receipt")


def limits(work):
    p = work / "decimal"
    p.mkdir()
    for file in ("main.pel", "main.peli"):
        shutil.copyfile(ROOT / "benchmarks/trial/decimal" / file, p / file)
    verifier = BIN / "pel-verify"
    config = p / "pel.toml"
    rejected = work / "rejected.elf"
    initial = dict(ENV, PEL_OPT="basic")
    for value, message in (("[81]", "two nonnegative"), ("[81, -1]", "two nonnegative"),
                           ("[81, 39]\nstep_limit = [81, 39]", "duplicate step_limit"),
                           ("[80, 39]", "could not prove step_limit")):
        config.write_text(f"step_limit = {value}\n")
        run(PEL, "build", p, env=initial, error=message)
        assert not (p / "build/decimal.linux").exists()
    config.write_text("step_limit = [81, 39]\n")
    first = approved(p, env=initial)
    assert first["step_limit"] == [81, 39] and "program_step_limit" in run(PEL, "report", p)
    assert "main.step_limit " in (p / "approved.lock").read_text()
    policy = work / "approved.json"
    run(PEL, "policy", p, "-o", policy)
    assert "meets_in" in json.loads(policy.read_text())["step_limit"]
    original = work / "original.pack"
    run(PEL, "pack", p, "-o", original)
    shutil.copyfile(ROOT / "benchmarks/revisions/decimal/main.pel", p / "main.pel")
    run(PEL, "build", p, env=dict(ENV, PEL_APPROVED="1"))
    second = info(p)
    assert second["linked_bytes"] < first["linked_bytes"] and first["steps_bound"] != second["steps_bound"]
    assert second["step_limit"] == first["step_limit"]
    revised = work / "revised.json"
    run(PEL, "policy", p, "-o", revised)
    assert policy.read_bytes() == revised.read_bytes()
    edited = work / "replacement.pack"
    run(PEL, "pack", p, "-o", edited)
    checks = json.loads(run(verifier, original, edited, "--policy", policy, "--json"))
    assert len(checks) == 2 and checks[0]["elf_sha256"] != checks[1]["elf_sha256"]
    assert all(c["verified"] and "program_step_limit" in c["checked_theorems"] for c in checks)
    assert checks[1]["shared_model_proofs"] > 0
    for line, message in (("step_limit = [82, 39]", "main step limit differs"),
                          ("", "missing checked theorem program_step_limit")):
        config.write_text(line + "\n")
        run(PEL, "build", p, error="contracts differ from")
        run(PEL, "approve", p)
        run(PEL, "build", p)
        wrong = work / ("changed.pack" if line else "missing.pack")
        run(PEL, "pack", p, "-o", wrong)
        refused = json.loads(run(verifier, wrong, "--policy", policy, "--extract", rejected, "--json", error=message))
        assert not refused["verified"] and not rejected.exists()
    assert not json.loads(run(verifier, "--unknown", "--json", error="pel-verify BUNDLE"))["verified"]


def reference_cases():
    digits = bytes.maketrans(b"0123456789", b"*" * 10)
    return {
        "first": lambda data: data[:1] if data.startswith(b"#") else b"",
        "mask": lambda data: data.translate(digits),
        "trim": lambda data: data.lstrip(b" \t"),
    }


def reference_examples(work, tools, env):
    share = tools.parent / "share/pel"
    inputs = (b"", b"#", b"##", b" \t ", b" \t Pel\n", b"Room 42\n", b"\n0 \t", bytes(range(256)))
    reference_snippets(share)
    for name, expected in reference_cases().items():
        p = shutil.copytree(share / "examples" / name, work / name)
        report = approved(p, tools / "pel", env)
        assert report["main_fixed"] and report["exact"] and not report["free"], name
        assert not report["assumptions"] and not report["given"], name
        exe = p / "build" / name
        for data in inputs:
            output = subprocess.check_output([exe], input=data, env=env, timeout=5)
            assert output == expected(data), (name, data, output)
        policy = work / f"{name}.json"
        bundle = work / f"{name}.pack"
        run(tools / "pel", "policy", p, "-o", policy, env=env)
        run(tools / "pel", "pack", p, "-o", bundle, env=env)
        receipt = json.loads(run(tools / "pel-verify", bundle, "--policy", policy, "--elf",
                                 exe.with_suffix(".linux"), "--json", env={"PATH": "/nonexistent"}))
        assert receipt["verified"], name
        assert {"program_machine_code", "program_traces"} <= set(receipt["checked_theorems"]), name

    print("Language reference examples passed", flush=True)


def reference_snippets(share):
    sources = [" ".join((share / "examples" / name / "main.pel").read_text().split())
               for name in reference_cases()]
    relay = share / "examples/recordrelay"
    for name in ("main.pel", "result.peli", "frame_finished.pel"):
        sources.append(" ".join((relay / name).read_text().split()))
    doc = (share / "docs/reference.md").read_text()
    snippets = re.findall(r"^```pel\n(.*?)^```$", doc, re.MULTILINE | re.DOTALL)
    assert snippets, "missing Pel examples in docs/reference.md"
    for snippet in snippets:
        assert any(" ".join(snippet.split()) in source for source in sources), snippet


def storage_examples(work, tools, env):
    share = tools.parent / "share/pel"
    for name in ("borrows", "views"):
        shutil.copytree(share / "examples" / name, work / "examples" / name)
    doc = (share / "docs/storage.md").read_text()
    parts = (work / "examples/borrows/parts.peli").read_text()
    snippets = re.findall(r"^```pel\n(.*?)^```$", doc, re.MULTILINE | re.DOTALL)
    assert snippets and all(snippet in parts for snippet in snippets)
    views = work / "examples/views"
    exports = {"views_" + name for name in json.loads((views / "pel.lib.json").read_bytes())["exports"]}
    local = work / "views.policy"
    run(tools / "pel", "policy", "--lib", views, "-o", local, env=env, cwd=work)
    guided = dict(env, PEL_OPT="guided", PEL_FACTS="memory", PEL_FAST="1")
    for name, policy, settings in (("views", local, env), ("optimized", share / "hol/clients/views.policy", guided)):
        library = work / name
        run(tools / "pel", "build", "--lib", views, "--policy", policy, "-o", library, env=settings, cwd=work)
        result = json.loads(run(tools / "pel-verify", "--library", library, "--policy", policy, "--json",
                                env={"PATH": "/nonexistent"}, cwd=work))
        assert result["verified"] and result["exports"].keys() == exports
        for entry in result["exports"].values():
            assert entry["verified"] and "program_machine_code" in entry["checked_theorems"]
    changed = json.loads(local.read_bytes())
    changed["exports"]["views_extract"]["stack_bytes"] += 16
    wrong = work / "changed.policy"
    wrong.write_text(json.dumps(changed, indent=2) + "\n")
    rejected = json.loads(run(tools / "pel-verify", "--library", work / "views", "--policy", wrong, "--json",
                              env={"PATH": "/nonexistent"}, cwd=work, error="stack requirement differs from policy"))
    assert rejected["verified"] is False
    print("Storage guide examples passed", flush=True)


def command_example(work, tools, env):
    import hashlib
    share = tools.parent / "share/pel"
    project = shutil.copytree(share / "examples/echoarg", work / "echo")
    pel = tools / "pel"
    build = project / "build"
    env = dict(env, PEL_FAST="1")
    run(pel, "build", project, env=env, cwd=work)
    review = json.loads(run(pel, "review", project, "--all", "--json", env=env, cwd=work))
    assert not review["assumptions"] and not review["missing_facts"]
    run(pel, "approve", project, "--all", "--expect", review["proposed_lock_sha256"], env=env, cwd=work)
    run(pel, "build", project, env=dict(env, PEL_APPROVED="1"), cwd=work)
    check = [sys.executable, "-I", "-B", share / "hol/roundtrip.py", project, build]
    run(*check, env=env, cwd=work)
    policy, bundle, output = (work / name for name in ("review.json", "echo.pack", "checked.elf"))
    run(pel, "policy", project, "-o", policy, env=env, cwd=work)
    run(pel, "pack", project, "-o", bundle, env=env, cwd=work)
    original = build / "echo.linux"
    receipt = json.loads(run(tools / "pel-verify", bundle, "--policy", policy, "--elf", original,
                             "--extract", output, "--json", env={"PATH": "/nonexistent"}, cwd=work))
    assert receipt["verified"] and receipt["target"] == "pel-linux-arm64-command-1"
    assert {"program_contract", "program_traces", "program_status"} <= set(receipt["checked_theorems"])
    assert receipt["policy_sha256"] == hashlib.sha256(policy.read_bytes()).hexdigest()
    assert output.read_bytes() == original.read_bytes()
    assert receipt["elf_sha256"] == hashlib.sha256(output.read_bytes()).hexdigest()
    source = project / "main.pel"
    body = source.read_text()
    anchor = "    writes\n{"
    assert body.count(anchor) == 1 and "free out[" not in body
    source.write_text(body.replace(anchor, "    free out[0..]\n" + anchor))
    run(*check, env=env, cwd=work, error="command free clauses differ from source")
    print("Linux command and source contract checks passed", flush=True)


def install(work, *, timing=True):
    import hashlib
    if os.environ.get("PEL_REQUIRE_LINUX") == "1" and not os.environ.get("PEL_LINUX_KERNEL"):
        raise SystemExit("set PEL_LINUX_KERNEL to run the standalone Linux receiver")
    new = work / "first install"
    run("sh", ROOT / "hol/install.sh", new, cwd=work)
    run("sh", ROOT / "hol/install.sh", new, cwd=work, error="needs a new directory")
    moved = work / "moved tools"
    new.rename(moved)
    tools = moved / "bin"
    home = work / "empty home"
    home.mkdir()
    env = dict(ENV, HOME=str(home), PATH=str(tools) + os.pathsep + ENV["PATH"])
    env.pop("PEL_CACHE")
    assert "OK" in run("shasum", "-a", "256", "-c", "SHA256SUMS", env=env, cwd=moved)
    for name in ("LICENSE", "docs/notices.md"):
        assert (moved / "share/pel" / name).read_bytes() == (ROOT / name).read_bytes()
    def call(*args, **kwargs):
        return run(*args, cwd=work, env=env, **kwargs)
    assert "pel policy" in call("pel", "--help")
    assert call("pel", "--version").strip() == "pel 0.1.1"
    assert "policy" in call("pel-verify", "--help")
    assert "pel-hol-3" in call("pel-verify", "--version")
    assert "pel-hol-3" in call("pel-check", "--version")
    assert "--graph" in call("pel-check", "--help")
    examples = moved / "share/pel/examples"
    p = shutil.copytree(examples / "upcase", work / "hello")
    call("pel", "build", "hello")
    assert (home / ".cache/pel").is_dir()
    assert call(p / "build/hello", data=b"Hello, Pel!") == "HELLO, PEL!"
    assert "program_traces" in call("pel", "report", "hello")
    bounded = json.loads(call("pel", "build", "hello", "--timeout", "600", "--json"))
    assert bounded["ok"] and bounded["report"]["main_fixed"]
    proposal = json.loads(call("pel", "review", "hello", "--json"))
    call("pel", "approve", "hello", "--expect", proposal["proposed_lock_sha256"])
    call("pel", "build", "hello")
    call("pel", "policy", "hello", "-o", "review.json")
    call("pel", "pack", "hello", "-o", "hello.pack")
    result = json.loads(call("pel-verify", "hello.pack", "--policy", "review.json", "--extract", "checked.elf", "--json"))
    assert result["verified"] and (work / "checked.elf").read_bytes() == (p / "build/hello.linux").read_bytes()
    changed = bytearray((work / "checked.elf").read_bytes())
    changed[-1] ^= 1
    (work / "changed.elf").write_bytes(changed)
    rejected = json.loads(call("pel-verify", "hello.pack", "--policy", "review.json", "--elf", "changed.elf",
                               "--json", error="supplied ELF differs from the bundle"))
    assert rejected["verified"] is False
    wrong = shutil.copytree(examples / "upcase", work / "wrongcase")
    source = wrong / "main.pel"
    source.write_text(source.read_text().replace("out[i] = c - 32;", "out[i] = c - 31;"))
    failed = json.loads(call("pel", "build", "wrongcase", "--json", error="could not prove"))
    assert failed["error"]["kind"] == "proof" and failed["failed_goals"]
    assert not (wrong / "build/wrongcase.linux").exists()
    reference_examples(work / "reference", tools, env)
    storage_examples(work / "storage", tools, env)
    if os.environ.get("PEL_LINUX_KERNEL"):
        linux = run(sys.executable, "-I", "-B", ROOT / "hol/linux.py", "--kernel", os.environ["PEL_LINUX_KERNEL"],
                    "--receiver", moved / "share/pel/linux-arm64/pel-verify", work / "hello.pack", work / "review.json")
        assert result["elf_sha256"] in linux and "PEL LINUX PASS 8" in linux
        print(linux.strip(), flush=True)
    else:
        print("Linux receiver skipped. Set PEL_LINUX_KERNEL to include it.", flush=True)
    command_example(work / "command", tools, env)
    if not timing:
        return
    p = shutil.copytree(examples / "chacha20", work / "timing project")
    b = p / "build"
    first = run("pel", "build", p, cwd=work, env=dict(env, PEL_FAST="1"))
    assert "double: driver" in first, first[-1500:]
    report = json.loads(call("pel", "report", p, "--json"))
    assert report["timing_theorem"] == "program_ct" and not report["exact"]
    assert (b / "ct/program_ct.holproof").stat().st_size > 100
    def hashes():
        return {f.name: hashlib.sha256(f.read_bytes()).hexdigest() for f in (b / "ct").glob("*.holproof")}
    before = hashes()
    def identical(output):
        now = hashes()
        changed = sorted(n for n in before.keys() | now.keys() if before.get(n) != now.get(n))
        assert not changed, f"timing proof bytes changed for {changed}\n{output[-1500:]}"
    warm = call("pel", "build", p)
    assert warm.count("same proof inputs and outputs") == 19, warm[-1500:]
    identical(warm)
    for _ in range(2):
        (b / "ct/word_ct.holproof").write_bytes(b"")
        repaired = call("pel", "build", p)
        assert "proved word_ct" in repaired and "proved program_ct" in repaired, repaired[-1500:]
        identical(repaired)
    call("pel", "pack", p, "-o", "timing.pack", error="exact contracts")
    assert not (work / "timing.pack").exists()
    helper = moved / "share/pel/hol/ct.py"
    helper.rename(helper.with_suffix(".absent"))
    p = shutil.copytree(examples / "chacha20", work / "incomplete")
    call("pel", "build", p, error="ct.py is not found")
    assert not list((p / "build").glob("*.thy"))


def preview(work):
    install(work, timing=False)
    delivery(work)


def producers(work):
    import hashlib
    import random
    import runpy
    timing = runpy.run_path(str(ROOT / "hol/runtime.py"))
    compiled = project(work, "exact_copy")
    first = approved(compiled, env=dict(ENV, PEL_OPT="basic"))
    policy = work / "original.json"
    run(PEL, "policy", compiled, "-o", policy)
    supplied = project(work, "wordcopy")
    assert (compiled / "main.pel").read_bytes() == (supplied / "main.pel").read_bytes()
    source = supplied / "copy.pel"
    original = source.read_text()
    assert original.split("    within")[0] == (compiled / "copy.pel").read_text().split("{")[0]
    approvals = ["approved.lock", "approved.text"]
    tight = project(work, "exact_copy", "optimized")
    approved(tight)
    env = dict(ENV, PEL_APPROVED="1")
    for name in approvals:
        shutil.copyfile(tight / name, supplied / name)
    run(PEL, "build", supplied, env=env, error="copy.proved.steps got worse")
    assert all((tight / name).read_bytes() == (supplied / name).read_bytes() for name in approvals)
    assert not (supplied / "build/wordcopy.linux").exists()
    for name in approvals:
        shutil.copyfile(compiled / name, supplied / name)
    for value, message in [(10, "copy.proved.steps got worse"), (7, "the given proof of copy does not pass")]:
        source.write_text(original.replace("+ 8 steps", f"+ {value} steps"))
        run(PEL, "build", supplied, env=env, error=message)
        assert all((compiled / name).read_bytes() == (supplied / name).read_bytes() for name in approvals)
        assert not (supplied / "build/wordcopy.linux").exists()
    source.write_text(original)
    run(PEL, "build", supplied, env=env)
    second = info(supplied)
    assert not first["given"] and second["given"] == ["copy"]
    assert first["stack_bytes"] == second["stack_bytes"] == 96
    assert second["updated_facts"] == ["copy.proved.steps"]
    assert all(r["main_fixed"] and r["exact"] and not r["free"] and not r["assumptions"] for r in (first, second))
    def lock(p):
        return {line.split()[0]: line.split()[1] for line in (p / "approved.lock").read_text().splitlines()[1:]}
    a, b = lock(compiled), lock(supplied)
    assert a.keys() == b.keys() and [k for k in a if a[k] != b[k]] == ["copy.proved.steps"]
    run(PEL, "policy", supplied, "-o", work / "second.json")
    assert (work / "second.json").read_bytes() == policy.read_bytes()
    native = [p / "build" / p.name for p in (compiled, supplied)]
    packs = [work / "compiled.pack", work / "supplied.pack"]
    for app, path in zip((compiled, supplied), packs):
        run(PEL, "pack", app, "-o", path)
    rows = json.loads(run(BIN / "pel-verify", *packs, "--policy", policy, "--json", cwd=work,
                          env=dict(PATH="/nonexistent", TMPDIR=str(work))))
    policy_sha = hashlib.sha256(policy.read_bytes()).hexdigest()
    assert len(rows) == 2 and all(r["verified"] and r["policy_sha256"] == policy_sha for r in rows)
    digests = [r["elf_sha256"] for r in rows]
    assert len(set(digests)) == 2
    data = (bytes(range(256)) * 4096)[:-1]
    sizes = [*range(257), 511, 512, 513, 4095, 4096, 4097, 65535, 65536, 65537, len(data)]
    for path in native:
        for size in sizes:
            r = subprocess.run([path], input=data[:size], capture_output=True, check=True, timeout=10)
            assert r.stdout == data[:size] and not r.stderr
    kernel = os.environ.get("PEL_LINUX_KERNEL")
    if kernel:
        vm = runpy.run_path(str(ROOT / "hol/linux.py"))
        runner = vm["tools"](work)
        for pack, row in zip(packs, rows):
            cases = ((str(n), None, data[:n], data[:n], False) for n in sizes)
            text = vm["test"](kernel, cases, (BIN / "linux-arm64/pel-verify", pack, policy), runner)
            assert f"PEL LINUX VERIFIED {row['inference_steps']} {row['elf_sha256']}" in text.splitlines()
    elif os.environ.get("PEL_REQUIRE_LINUX") == "1":
        raise SystemExit("set PEL_LINUX_KERNEL to exercise both producers on Linux")
    else:
        print("Linux producer comparison skipped. Set PEL_LINUX_KERNEL to include it.", flush=True)
    hashes = [next(t["sha256"] for t in report["targets"] if t["target"] == "macos-arm64")
              for report in (first, second)]
    result = dict(linux=bool(kernel), cases_per_program=len(sizes), policy_sha256=policy_sha,
                  elf_sha256=digests, linked_bytes=[r["linked_bytes"] for r in (first, second)],
                  updated_facts=second["updated_facts"], warmup=timing["WARMUP"], seed=timing["SEED"], timings={})
    rng = random.Random(result["seed"])
    for n in (0, 4096, len(data)):
        row = timing["paired"](native, hashes, data[:n], data[:n], rng)
        result["timings"][str(n)] = row
        print(f"copy {n} bytes, median {row['original_ns']} to {row['alternate_ns']} ns", flush=True)
    if os.environ.get("PEL_GA_RESULTS"):
        with (Path(os.environ["PEL_GA_RESULTS"]) / "producers.json").open("x") as out:
            json.dump(result, out, sort_keys=True)
            out.write("\n")


def trial(work, revisions=False):
    tools = work / "tools"
    run("sh", ROOT / "hol/install.sh", tools)
    jobs = os.environ.get("PEL_TRIAL_JOBS", "3" if (os.cpu_count() or 1) >= 10 else "2")
    command = [sys.executable, "-I", "-B", ROOT / "hol/trial.py", "--tools", tools,
               "--cache", ENV["PEL_CACHE"], "--strict", "--budget", "--jobs", jobs]
    def retain(name, path):
        if path.exists() and os.environ.get("PEL_GA_RESULTS"):
            out = Path(os.environ["PEL_GA_RESULTS"]) / (name + ".json")
            with out.open("xb") as f:
                f.write(path.read_bytes())

    def execute(name, *extra):
        try:
            subprocess.run(command + ["--work", work / name, *extra], check=True)
        finally:
            retain(name, work / name / "results.json")

    execute("trial")
    if revisions:
        execute("revisions", "--baseline", work / "trial")
        print("ga revisions passed", flush=True)
        subprocess.run([sys.executable, "-I", "-B", ROOT / "hol/receiver.py", "--verifier", tools / "bin/pel-verify",
                        "--baseline", work / "trial", "--revisions", work / "revisions",
                        "--output", work / "batch.json"], check=True)
        retain("batch", work / "batch.json")
        print("ga batch passed", flush=True)


PHASES = {"exact": exact, "evidence": evidence, "delivery": delivery, "entries": entries, "install": install,
          "interfaces": interfaces, "producer": producer, "limits": limits,
          "observations": observations, "review": review, "producers": producers, "trial": trial}


def main():
    parser = argparse.ArgumentParser(description="Check the release programs in temporary directories.")
    parser.add_argument("phase", choices=list(PHASES) + ["preview", "revisions", "all"], default="all", nargs="?")
    args = parser.parse_args()
    phases = {"preview": preview} if args.phase == "preview" else PHASES
    for name, phase in phases.items():
        if args.phase in ("all", name) or (name == "trial" and args.phase == "revisions"):
            with tempfile.TemporaryDirectory(prefix="pel-" + name + "-") as tmp:
                work = Path(tmp).resolve()
                if name == "trial":
                    trial(work, args.phase != "trial")
                else:
                    phase(work)
            print(f"ga {name} passed", flush=True)


if __name__ == "__main__":
    main()
