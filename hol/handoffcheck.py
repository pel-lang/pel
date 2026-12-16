import hashlib
import json
import re
import shutil
from pathlib import Path


class Rejected(Exception):
    pass


def require(ok, reason):
    if not ok:
        raise Rejected(reason)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(data):
    return json.dumps(data, indent=2, ensure_ascii=False) + "\n"


EXPORT = "push_all8"
OWNER = "owner b: u8 storage 0 length 1 result length; spare pel__own_b[result..]"

POLICIES = {
    "policy_owner_dropped": (lambda e: e.pop("owners"), "missing checked theorem pel_main_unique_pel__own_b"),
    "policy_owner_length": (lambda e: e["owners"][0].update(length=2), "owner records differ from policy"),
    "policy_owner_element": (lambda e: e["owners"][0].update(element="u64"), "owner records differ from policy"),
    "policy_owner_renamed": (lambda e: e["owners"][0].update(name="c"), "missing checked theorem pel_main_unique_pel__own_b"),
}


def tampered_policy(policy, library, change):
    data = json.loads(policy.read_bytes())
    require(canonical(data).encode() == policy.read_bytes(), "policy is not canonical")
    entry = data["exports"][library + "_" + EXPORT]
    require(entry["owners"] == [dict(name="b", element="u8", storage=0, length=1, result="length")], "unexpected owner record")
    change(entry)
    return canonical(data)


def stale(build, unit, replaced):
    for line in (build / (unit + ".uses")).read_text().splitlines():
        path = Path(line).resolve()
        if path in replaced:
            return True
        if path.parent == build.resolve() and (build / (path.stem + ".uses")).is_file() and stale(build, path.stem, replaced):
            return True
    return False


def reprove(s, build, unit, root, replaced, reject=None, label=""):
    uses = []
    for line in (build / (unit + ".uses")).read_text().splitlines():
        path = Path(line)
        key = path.resolve()
        if key not in replaced and key.parent == build.resolve() and (build / (key.stem + ".uses")).is_file() \
                and stale(build, key.stem, replaced):
            replaced[key] = reprove(s, build, key.stem, root, replaced, label=label)
        uses.append(replaced.get(key, path))
    source = root / (unit + ".thy")
    if not source.exists():
        shutil.copyfile(build / (unit + ".thy"), source)
    output, trace = root / (unit + ".lib"), root / (unit + ".holproof")
    s.run(s.bin / "pel-prover", *[a for u in uses for a in ("--use", u)], "--save", output, source, "--export", trace,
          reject=reject, name=f"handoff {label} {unit}")
    require(output.is_file() == (reject is None) and trace.is_file() == (reject is None), "unexpected proof output " + unit)
    return output


def evidence(s, library, app, kit, policy):
    rejected = {}
    root = s.work / "altered-handoff"
    root.mkdir()
    for label, (change, reason) in POLICIES.items():
        folder = root / label
        folder.mkdir()
        shutil.copytree(kit / "proofs", folder / "proofs")
        tampered = folder / "policy.json"
        tampered.write_text(tampered_policy(policy, library, change))
        s.run(s.verifier, "--assemble-library", folder, "--policy", tampered, env={"PATH": "/no-tools"},
              reject=reason, name="handoff " + label)
        require(not (folder / (library + ".h")).exists(), "assembled a library from " + label)
        rejected[label] = dict(policy_sha256=sha(tampered.read_bytes()), reason=reason)
    control = root / "control"
    control.mkdir()
    shutil.copytree(kit / "proofs", control / "proofs")
    s.run(s.verifier, "--assemble-library", control, "--policy", policy, env={"PATH": "/no-tools"}, name="handoff control")
    for name in (library + ".h", library + ".rs"):
        require((control / name).read_bytes() == (kit / name).read_bytes(), "control assembly differs: " + name)

    header = root / "header_order"
    shutil.copytree(kit, header)
    text = (header / (library + ".h")).read_text()
    swapped = text.replace("size_t b_cap, size_t b_len", "size_t b_len, size_t b_cap", 1)
    require(swapped != text, "expected owner names in the header")
    (header / (library + ".h")).write_text(swapped)
    reason = "library artifact differs: " + library + ".h"
    s.verify(header, policy, reject=reason)
    rejected["header_order"] = dict(reason=reason)

    project, = app.glob("build/library-1/*/" + EXPORT)
    s.run(s.verifier, "--draft-library", library, project, env={"PATH": "/no-tools"}, name="handoff draft control")
    lock = root / "lock_owner" / EXPORT
    shutil.copytree(project, lock)
    text = (lock / "approved.lock").read_text()
    line = "main.owner " + sha(OWNER.encode())
    require(text.count("\n" + line + "\n") == 1, "expected the owner approval")
    changed = text.replace(line, "main.owner " + sha(OWNER.replace("length 1", "length 2").encode()))
    (lock / "approved.lock").write_text(changed)
    report = (lock / "build/report.json").read_text()
    digest = re.search(r'"lock_sha256": "([0-9a-f]{64})"', report)[1]
    require(digest == sha(text.encode()), "unexpected lock digest")
    (lock / "build/report.json").write_text(report.replace(digest, sha(changed.encode())))
    reason = "owner record differs from approval"
    s.run(s.verifier, "--draft-library", library, lock, env={"PATH": "/no-tools"}, reject=reason, name="handoff lock")
    rejected["lock_owner"] = dict(reason=reason)

    spare = root / "report_spare" / EXPORT
    shutil.copytree(project, spare)
    report = (spare / "build/report.json").read_text()
    mark = ', "main: free pel__own_b[pel__new_b..]"'
    require(report.count(mark) == 1, "expected the owner spare report")
    (spare / "build/report.json").write_text(report.replace(mark, ""))
    reason = "function output is not uniquely determined"
    s.run(s.verifier, "--draft-library", library, spare, env={"PATH": "/no-tools"}, reject=reason, name="handoff spare")
    rejected["report_spare"] = dict(reason=reason)

    for label, caller, unit, reason in (
        ("callee_growth", EXPORT, "push_all__pel_u8_face", "condition: r 2 + r 4 <= r 1 ==> k1 0 = r 2 + r 4"),
        ("callee_bound", "copy8", "push_all8_face", "condition: k1 0 <= r 3"),
    ):
        build, = app.glob("build/library-1/*/" + caller + "/build")
        folder = root / label
        folder.mkdir()
        text = (build / (unit + ".thy")).read_text()
        bound = " /\\ (v_pel__new_b <= (sq_len s_pel__own_b));"
        grown = "==> (v_pel__new_b = (v_pel__len_b + (sq_len s_src))))"
        require(text.count(bound) == 1 and text.count(grown) == 1, "expected the callee owner bound")
        changed = text.replace(grown, "==> (v_pel__len_b <= v_pel__new_b))")
        if label == "callee_bound":
            changed = changed.replace(bound, ";")
        (folder / (unit + ".thy")).write_text(changed)
        replaced = {}
        replaced[(build / (unit + ".lib")).resolve()] = reprove(s, build, unit, folder, replaced, label=label)
        reprove(s, build, "main_body", folder, replaced, reject=reason, label=label)
        rejected[label] = dict(caller=caller, replacement=unit, unit="main_body", reason=reason)
    return rejected


def counterexamples(code):
    require(len(code) >= 16 and len(code) % 4 == 0, "expected an ARM64 function")
    words = [int.from_bytes(code[i:i + 4], "little") for i in range(0, len(code), 4)]
    def encode(values):
        return b"".join(v.to_bytes(4, "little") for v in values)

    def moved(word, target):
        return word & ~0x1f0000 == 0xaa0003e0 | target

    order = [i for i in range(2, len(words)) if words[i] & ~0x3e0 == 0xd63f0000
             and moved(words[i - 2], 1) and moved(words[i - 1], 2)]
    require(len(order) == 1, "expected the capacity and length moves before a single indirect call")
    at = order[0]
    swap = words.copy()
    swap[at - 2], swap[at - 1] = words[at - 1] - 1, words[at - 2] + 1
    ret = 0xd65f03c0
    store_at_capacity = 0x3821681f
    return_capacity_plus_one = 0x91000420
    return_length = 0xaa0203e0
    cases = dict(past_capacity=encode([store_at_capacity, return_length, ret] + words[3:]),
                 excessive_length=encode([return_capacity_plus_one, ret] + words[2:]),
                 swapped_arguments=encode(swap))
    require(len({code, *cases.values()}) == 4, "identical handoff images")
    return cases


def reject_images(s, project):
    import sys
    original = (project / EXPORT).read_bytes()
    images = counterexamples(original)
    reason = "program_machine differs from "
    for name, image in images.items():
        path = s.work / ("handoff-" + name + ".bin")
        path.write_bytes(image)
        logs = s.work / ("handoff-" + name + "-checks")
        s.run(sys.executable, "-I", "-B", s.share / "hol/checkall.py", "--go", s.bin / "pel-check",
              "--py", "all", "--jobs", "1", "--log", logs, "--image", project / "program.holproof",
              "program_machine", path, project, reject=reason, name="handoff " + name)
        require(all(reason + str(path) in (logs / log).read_text() for log in ("go0.log", "py0.log")),
                "both checkers must reject " + name)
    return dict(original=original.hex(), rejected={name: sha(image) for name, image in images.items()})
