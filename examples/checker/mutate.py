import random
import re
import subprocess
import sys
src = open(sys.argv[1], "rb").read().split(b"\n")
random.seed(int(sys.argv[2]))
N = int(sys.argv[3])
exe = sys.argv[4]
diff = acc = 0
for it in range(N):
    lines = list(src)
    i = random.randrange(1, len(lines) - 1)
    m = random.randrange(6)
    parts = lines[i].split()
    if m == 0 and len(parts) > 1:
        j = random.randrange(1, len(parts))
        if parts[j].isdigit():
            parts[j] = str(max(0, int(parts[j]) + random.choice([-1, 1, -2, 2]))).encode()
        lines[i] = b" ".join(parts)
    elif m == 1:
        del lines[i]
    elif m == 2:
        lines[i], lines[i + 1] = lines[i + 1], lines[i]
    elif m == 3 and len(parts) > 2:
        parts[1], parts[2] = parts[2], parts[1]
        lines[i] = b" ".join(parts)
    elif m == 4:
        parts[0] = random.choice([b"REFL", b"TRANS", b"COMB", b"EQMP", b"DEDUCT", b"ASSUME", b"BETA", b"a", b"l", b"ABS", b"INST"])
        lines[i] = b" ".join(parts)
    else:
        lines = lines[:i]
    data = b"\n".join(lines)
    open(sys.argv[5], "wb").write(data)
    r = subprocess.run([sys.argv[6], sys.argv[5]], capture_output=True, text=True)
    go = re.match(r"ok: (\d+) inference steps,", r.stdout)
    if (r.returncode, bool(go), r.stdout.startswith("rejected: ")) not in ((0, True, False), (1, False, True)):
        sys.exit(f"pel-check failed on mutation {it} with status {r.returncode}: {r.stderr[:200]}")
    mine = subprocess.run([exe], input=data, capture_output=True, check=True).stdout
    if not re.fullmatch(rb"(accepted|rejected) \d+\n", mine):
        sys.exit(f"unexpected checker output on mutation {it}: {mine[:200]!r}")
    ok = mine.startswith(b"accepted ")
    go_steps = int(go[1]) if go else None
    go = bool(go)
    acc += go
    if ok != go or ok and int(mine.split()[1]) != go_steps:
        diff += 1
        print("DIFF", it, i, m, "go", go, r.stdout[:120].strip(), "mine", mine, src[i], lines[i] if i < len(lines) else b"")
print("mutations", N, "pel-check accepted", acc, "differences", diff)
sys.exit(int(diff != 0))
