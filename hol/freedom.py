import json
import os
import sys

dims = ["result", "bytes", "footprint", "stack", "steps", "reads"]
total = {d: [0, 0] for d in dims}
rows = []
exact = []
for proj in sys.argv[1:]:
    out = os.path.join(proj, "build")
    if not os.path.isdir(out):
        continue
    names = sorted(f for f in os.listdir(out) if f.endswith(".freedom.json"))
    missing = []
    for f in names:
        j = json.load(open(os.path.join(out, f)))
        res = j.get("result")
        cells = {
            "result": None if res is None else res["fixed"],
            "bytes": None if not j["bytes"] else all(b["fixed"] == "all" for b in j["bytes"]),
            "footprint": j["stack"]["total"] is not None,
            "stack": j["stack"]["total"] is not None,
            "steps": j["steps"]["bound"] is not None,
            "reads": None if j["events"]["clause"] is None else False,
        }
        for d in dims:
            if cells[d] is not None:
                total[d][1] += 1
                total[d][0] += 1 if cells[d] else 0
        rows.append((os.path.basename(proj), j["function"], j["kind"], cells, j["stack"].get("total"), j["steps"]["bound"], j["seconds"]))
        missing += j["exact_mode"]
    exact.append((os.path.basename(proj), missing))

mark = lambda v: "-" if v is None else ("yes" if v else "no")
print("| example | function | kind | result | bytes | footprint | stack | steps | reads | stack bytes | step bound | s |")
print("|---|---|---|---|---|---|---|---|---|---|---|---|")
for p, f, k, c, st, sb, s in rows:
    print(f"| {p} | {f} | {k} | " + " | ".join(mark(c[d]) for d in dims) + f" | {'' if st is None else st} | {sb or ''} | {s} |")
print()
print("| dimension | exact or bounded | of |")
print("|---|---|---|")
for d in dims:
    print(f"| {d} | {total[d][0]} | {total[d][1]} |")
print()
print(f"exact mode: {sum(1 for _, m in exact if not m)} of {len(exact)} examples pass as they are")
for p, m in exact:
    for line in m:
        print(f"  {p}: " + line.replace("\n", "\n      "))
print(f"freedom: {len(rows)} functions in {len(exact)} examples, {sum(r[6] for r in rows):.1f} s")
