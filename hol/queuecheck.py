import json
from pathlib import Path
import runpy


ROOT = Path(__file__).resolve().parents[1]
WORDS = runpy.run_path(str(ROOT / "hol/mappedcheck.py"))
require = WORDS["require"]
APPS = {"mapqueue": (272, {"ring_expand__pel_u64", "copy_within__pel_u64"}),
        "mapoffer": (192, {"advance_index", "ring_offer__pel_u64"}),
        "mappoll": (288, {"advance_index", "ring_poll__pel_u64"})}
POST = "the postcondition does not follow"
MUTANTS = {
    "value": ("mappoll", "area[3] = word;", "area[3] = 0;", POST),
    "state": ("mapoffer", "if area[1] > n { return 2; }", "", "what ring_offer__pel_u64 requires does not follow"),
    "capacity": ("mapqueue", "area[2] = width as u64;", "area[2] = cap as u64;", POST),
    "prefix": ("mapqueue", "area[4 + j] == old(area)[4 + j]", "area[4 + j] == area[4 + j]",
               "could not prove uniqueness of area"),
    "order": ("mapqueue", "old(area)[4 + old(area)[0] + j]", "old(area)[4 + j]", POST),
}


def workload():
    seed = 0x1A75D30B4E216C7D
    steps = 196608
    count = pushed = rejected = popped = empty = peak = 0
    for i in range(steps):
        capacity = (1 + i // 65536) * 8192 - 4
        seed = (seed * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        if seed >> 60 >= 6:
            if count < capacity:
                count += 1
                pushed += 1
                peak = max(peak, count)
            else:
                rejected += 1
        elif count:
            count -= 1
            popped += 1
        else:
            empty += 1
    return dict(steps=steps, pushed=pushed, rejected=rejected, popped=popped, empty=empty, peak=peak, remaining=count)


def source_checks(s, env):
    for key, (name, old, new, why) in MUTANTS.items():
        root = s.example(name, "queue-invalid-" + key)
        main = root / "main.pel"
        text = main.read_text()
        require(text.count(old) == 1, "missing queue mutation " + key)
        main.write_text(text.replace(old, new))
        policy = s.work / ("denied-" + key)
        rejected = json.loads(s.run(s.pel, "policy", "--app", root, "-o", policy, "--fast", "--jobs", "1", "--json",
                                    env=env, reject=why, name="queue reject " + key))
        require(rejected["verified"] is False and why in rejected["error"] and not policy.exists(),
                "invalid queue was approved " + key)


def queue(s):
    stats = workload()
    expected = (" ".join(map(str, stats.values())) + "\n").encode()
    data = WORDS["word_regions"](s, "queue", APPS, ("ring",), expected, source_checks)
    return dict(data, workload=stats)


def release_queue(root, system, logs):
    data = system["queue"]
    require(data["workload"] == workload(), "different queue workload")
    record = WORDS["release_regions"](root, system, logs, "queue", APPS, MUTANTS)
    apps = data["apps"]
    require(apps["mapoffer"]["proofs"]["advance_index_body"] == apps["mappoll"]["proofs"]["advance_index_body"],
            "different queue index proofs")
    return dict(record, workload=data["workload"])
