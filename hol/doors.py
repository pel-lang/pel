import os
import sys

bad = 0
for d in sys.argv[1:]:
    b = os.path.join(d, "build")
    names = sorted(f[: -len(".door.thy")] for f in os.listdir(b) if f.endswith(".door.thy"))
    bodies = sorted(f[: -len("_body.thy")] for f in os.listdir(b) if f.endswith("_body.thy"))
    if names != bodies:
        print(f"{d}: pel door wrote {names}, the build proved {bodies}")
        bad = 1
    for n in names:
        door = open(os.path.join(b, n + ".door.thy")).read().strip()
        body = open(os.path.join(b, n + "_body.thy")).read()
        head = f"theorem pel_{n}_accepted:"
        if door.startswith("--"):
            if head in body:
                print(f"{d}: {n}: pel door states no theorem, the build proves one")
                bad = 1
            continue
        i = body.find(head)
        if i < 0:
            claim = " ".join(door[len(head):].split())
            if claim not in open(os.path.join(b, "program.thy")).read():
                print(f"{d}: {n}: the theorem pel door states is neither proved nor assumed")
                bad = 1
            continue
        j = body.find("\nproof", i)
        if body[i:j].strip() != door:
            print(f"{d}: {n}: pel door states a theorem other than the one the build proves")
            bad = 1
sys.exit(bad)
