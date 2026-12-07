import os
import re
import sys

left = {("tally", "tally"): "a slice of structs", ("marks", "mark"): "a slice of structs", ("bank", "move"): "two &mut structs"}
bad = 0
seen = 0
for d in sys.argv[1:]:
    name = os.path.basename(d.rstrip("/"))
    files = [f for f in os.listdir(d) if f.endswith(".pel") or f.endswith(".peli")]
    text = "".join(open(os.path.join(d, f)).read() + "\n" for f in files)
    types = set(re.findall(r"^(?:pub )?(?:struct|enum)\s+(\w+)", text, re.M))
    if not types:
        continue
    for m in re.finditer(r"^pub fn (\w+)\s*\(([^)]*)\)\s*(?:->\s*\(\s*\w+\s*:\s*([^)]*)\))?", text, re.M):
        f, params, result = m.group(1), m.group(2), m.group(3) or ""
        if not set(re.findall(r"\w+", params + " " + result)) & types:
            continue
        b = os.path.join(d, "build")
        if not os.path.exists(os.path.join(b, f + "_face.thy")):
            continue
        shape = os.path.join(b, f + "_shape.thy")
        ok = os.path.exists(shape) and f"theorem pel_{f}_vspec_same:" in open(shape).read()
        if (name, f) in left:
            if ok:
                print(f"{d}: {f} now has a value form; take it off the list")
                bad = 1
            continue
        seen += 1
        if not ok:
            print(f"{d}: {f} has a struct or an enum in its signature and no pel_{f}_vspec_same")
            bad = 1
if bad:
    sys.exit(1)
print(f"values: ok ({seen} functions; left: " + ", ".join(f"{p}/{f} ({w})" for (p, f), w in sorted(left.items())) + ")")
