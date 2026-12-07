import json
import os
import sys

FIELDS = ["label", "text", "kind", "source", "inside", "status", "ms", "message", "proof_file", "hash", "binders", "logic", "state", "hyps", "goal"]
STATUS = {"proved", "failed", "timeout", "given", "given_failed", "stale", "unfinished", "admitted", "replayed"}

bad = 0
count = 0
for d in sys.argv[1:]:
    b = os.path.join(d, "build")
    bodies = sorted(f[: -len("_body.thy")] for f in os.listdir(b) if f.endswith("_body.thy"))
    for n in bodies:
        path = os.path.join(b, n + ".link.json")
        try:
            data = json.load(open(path))
        except Exception as e:
            print(f"{path}: {e}")
            bad = 1
            continue
        if data.get("function") != n or not isinstance(data.get("labels"), list):
            print(f"{path}: no function {n} or no list of labels")
            bad = 1
            continue
        names = set()
        for l in data["labels"]:
            count += 1
            missing = [f for f in FIELDS if f not in l]
            if missing:
                print(f"{path}: {l.get('label')}: missing {missing}")
                bad = 1
            if l.get("status") not in STATUS or len(l.get("hash", "")) != 16 or l["label"] in names:
                print(f"{path}: {l.get('label')}: bad status, hash or a name used twice")
                bad = 1
            names.add(l["label"])
            if data.get("proved") and not os.path.exists(os.path.join(b, n + "_body.goals", l["label"] + ".thy")):
                print(f"{path}: {l['label']}: no goal file")
                bad = 1
print(f"links: {count} labels")
sys.exit(bad)
