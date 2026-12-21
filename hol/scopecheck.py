import json
from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
REGIONS = runpy.run_path(str(ROOT / "hol/mappedcheck.py"))
require = REGIONS["require"]
APPS = {"scoperead": (144, {"take_be32"}),
        "scopewrite": (240, {"try_add__pel_u32", "try_number__pel_u32", "try_extent__pel_u32"})}
TARGETS = {"scoperead": "scope", "scopewrite": "scope64"}
POST = "the postcondition does not follow"
MUTANTS = {
    "short": ("scoperead", "requested - offset < 4", "requested - offset < 3", POST),
    "value": ("scoperead", "return value as usize;", "return 0;", POST),
    "grant": ("scoperead", "requires requested <= data.len()", "requires requested < data.len()", "must accept all granted capacities"),
    "store": ("scopewrite", "data[0] = end as u64", "data[0] = 0", POST),
    "code": ("scopewrite", "4294967296 + code", "4294967295 + code", POST),
}


def workload():
    seed = 0xde3c1691452f2abb
    errors = 0
    steps = 8192
    for i in range(steps):
        seed = (seed * 6364136223846793005 + 1) % (1 << 64)
        count = 1 + seed % 196608
        k = [(1 << 64) - 1, (1 << 32) - 1, max(0, count - 4), seed >> 48][i % 4]
        errors += int(k + 4 > count if i % 3 == 0 else count + k >= (1 << 32))
    return dict(steps=steps, errors=errors)


POLICIES = {
    "persistent": ("format", "pel-linux-arm64-region-1", "bundle scope differs from policy"),
    "units": ("format", "pel-linux-arm64-scope64-1", "unexpected policy format or output"),
    "frame": ("stack_bytes", 112, "stack requirement differs from policy"),
    "model": ("model_sha256", "0" * 64, "machine model differs from policy"),
    "cleanup": ("scope_wrapper", "0" * 64, "scope_wrapper differs from policy"),
}


def source_checks(s, env):
    original = (s.share / "hol/clients/scoperead.policy").read_text()
    fields = json.loads(original)
    for key, (field, value, why) in POLICIES.items():
        policy = s.work / (key + ".policy")
        obj = s.work / (key + ".o")
        old = fields.get(field, fields["theorem_sha256"].get(field))
        fragment = json.dumps(field) + ": "
        previous = fragment + json.dumps(old)
        require(original.count(previous) == 1 and old != value, "missing policy mutation " + key)
        policy.write_text(original.replace(previous, fragment + json.dumps(value)))
        denied = json.loads(s.run(s.verifier, s.work / "scoperead-linux/scoperead.pack", "--policy", policy,
                                  "--symbol", "pel_scoperead", "--object", obj, "--json", env={"PATH": "/no-tools"},
                                  reject=why, name="scopemap reject " + key))
        require(denied["verified"] is False and not obj.exists(), "published a false scope policy " + key)
    for key, (name, old, new, why) in MUTANTS.items():
        root = s.example(name, "scope-invalid-" + key)
        main = root / "main.pel"
        text = main.read_text()
        require(text.count(old) == 1, "scope mutation " + key)
        main.write_text(text.replace(old, new))
        policy = s.work / ("denied-" + key)
        rejected = json.loads(s.run(s.pel, "policy", "--app", root, "-o", policy, "--fast", "--jobs", "1", "--json",
                                    env=dict(env, PEL_NO_DIAGNOSE="1"), reject=why, name="scopemap reject " + key))
        require(rejected["verified"] is False and why in rejected["error"] and not policy.exists(),
                "invalid scope was approved " + key)


def scopemap(s):
    stats = workload()
    expected = (" ".join(map(str, stats.values())) + "\n").encode()
    data = REGIONS["word_regions"](s, "scopemap", APPS, ("integers",), expected, source_checks, TARGETS)
    return dict(data, workload=stats)


def release_scopemap(root, system, logs):
    data = system["scopemap"]
    require(data["workload"] == workload(), "different cleanup workload")
    record = REGIONS["release_regions"](root, system, logs, "scopemap", APPS, {**MUTANTS, **POLICIES}, TARGETS)
    return dict(record, workload=data["workload"])
